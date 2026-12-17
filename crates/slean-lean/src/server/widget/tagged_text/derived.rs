//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Widget.instInhabitedTaggedText`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Widget.instInhabitedTaggedText", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_widget_inst_inhabited_tagged_text() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_WIDGET_INSTINHABITEDTAGGEDTEXT_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Widget.instInhabitedTaggedText.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Widget.instInhabitedTaggedText.default", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_widget_inst_inhabited_tagged_text_default() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_WIDGET_INSTINHABITEDTAGGEDTEXT_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Widget.instBEqTaggedText`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Widget.instBEqTaggedText", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::BEq<lean_obj::Obj>"))]
pub fn lean_widget_inst_beq_tagged_text<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_widget_instbeqtaggedtext_beq_boxed_2(
        lean_obj::Obj::boxed(0), x_2.clone()));
    x_3
}
/// `Lean.Widget.instFromJsonTaggedText`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Widget.instFromJsonTaggedText", erased = [0], red_arg(x1), types(x1 = "lean_types::lean::data::json::from_to_json::basic::FromJson<lean_obj::Obj>"))]
pub fn lean_widget_inst_from_json_tagged_text<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_widget_instfromjsontaggedtext_fromjson_2(
        lean_obj::Obj::boxed(0), x_2.clone()));
    x_3
}
/// `Lean.Widget.instFromJsonTaggedText.fromJson._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Widget.instFromJsonTaggedText.fromJson._redArg",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj")
)]
pub fn lean_widget_inst_from_json_tagged_text_from_json_red_arg<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: A1,
        x_2: A2) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = call_l_lean_json_gettag_x3f(x_2.clone());
    match x_3.unbox().unwrap_or_else(|| usize::from(x_3.tag().expect(
        "an object"))) { 0 => { let x_4: lean_obj::Obj = K_L_LEAN_WIDGET_INSTFROMJSONTAGGEDTEXT_FROMJSON___REDARG___CLOSED__1.get().clone();
        x_4 } 1 => { let x_5: lean_obj::Obj = x_3.ctor().expect("a constructor").field(0).clone();
        let jp_1 = |x_6: lean_obj::Obj, x_7: u8| { let x_8: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_9: lean_obj::Obj = K_L_LEAN_WIDGET_INSTFROMJSONTAGGEDTEXT_FROMJSON___REDARG___CLOSED__2.get().clone();
        let x_10: u8 = u8::from(<lean_obj::LString as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_5)).as_str() == <lean_obj::LString as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_9)).as_str());
        match x_10 as usize { 0 => { let x_11: lean_obj::Obj = K_L_LEAN_WIDGET_INSTFROMJSONTAGGEDTEXT_FROMJSON___REDARG___CLOSED__3.get().clone();
        let x_12: u8 = u8::from(<lean_obj::LString as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_5)).as_str() == <lean_obj::LString as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_11)).as_str());
        match x_12 as usize { 0 => { let x_13: lean_obj::Obj = K_L_LEAN_WIDGET_INSTFROMJSONTAGGEDTEXT_FROMJSON___REDARG___CLOSED__4.get().clone();
        let x_14: u8 = u8::from(<lean_obj::LString as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_5)).as_str() == <lean_obj::LString as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_13)).as_str());
        match x_14 as usize { 0 => { let x_15: lean_obj::Obj = K_L_LEAN_WIDGET_INSTFROMJSONTAGGEDTEXT_FROMJSON___REDARG___CLOSED__6.get().clone();
        x_15 } 1 => { let x_16: lean_obj::Obj = lean_obj::Obj::boxed(2); let x_17: lean_obj::Obj = lean_obj::Obj::boxed(
        0); let x_18: lean_obj::Obj = call_l_lean_json_parsectorfields(x_2.clone(), &x_13, x_16.clone(), x_17.clone());
        match x_18.unbox().unwrap_or_else(|| usize::from(x_18.tag().expect(
        "an object"))) { 0 => { let x_19: lean_obj::Obj = x_18.ctor().expect("a constructor").field(0).clone();
        let jp_2 = |x_20: lean_obj::Obj, x_21: u8| { let jp_3 = |x_22: lean_obj::Obj| {  x_22 };
        match x_21 as usize { 0 => {  jp_3(x_20.clone()) } 1 => { let x_23: lean_obj::Obj = lean_obj::Obj::new_ctor(0,
        [x_19.clone()], 0).finish(); jp_3(x_23.clone()) } _ => unreachable!("a constructor the case lists") } };
        let x_24: u8 = u8::from(!x_18.is_exclusive()); match x_24 as usize { 0 => {  jp_2(x_18.clone(),
        x_24) } 1 => {  jp_2(lean_obj::Obj::boxed(0), x_24) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_25: lean_obj::Obj = x_18.ctor().expect("a constructor").field(
        0).clone(); let x_26: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_27: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_26)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_25)).get(i as usize)).cloned().unwrap_or_else(|| std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_8).clone());
        let x_28: lean_obj::Obj = <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&x_1.clone()).apply(
        vec![x_27.clone()]); match x_28.unbox().unwrap_or_else(|| usize::from(x_28.tag().expect(
        "an object"))) { 0 => { let x_29: lean_obj::Obj = x_28.ctor().expect("a constructor").field(0).clone();
        let jp_4 = |x_30: lean_obj::Obj, x_31: u8| { let jp_5 = |x_32: lean_obj::Obj| {  x_32 };
        match x_31 as usize { 0 => {  jp_5(x_30.clone()) } 1 => { let x_33: lean_obj::Obj = lean_obj::Obj::new_ctor(0,
        [x_29.clone()], 0).finish(); jp_5(x_33.clone()) } _ => unreachable!("a constructor the case lists") } };
        let x_34: u8 = u8::from(!x_28.is_exclusive()); match x_34 as usize { 0 => {  jp_4(x_28.clone(),
        x_34) } 1 => {  jp_4(lean_obj::Obj::boxed(0), x_34) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_35: lean_obj::Obj = x_28.ctor().expect("a constructor").field(
        0).clone(); let x_36: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let x_37: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_36)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_25)).get(i as usize)).cloned().unwrap_or_else(|| std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_8).clone());
        let x_38: lean_obj::Obj = call_l_lean_widget_instfromjsontaggedtext_fromjson_redarg(x_1.clone(), x_37.clone());
        match x_38.unbox().unwrap_or_else(|| usize::from(x_38.tag().expect(
        "an object"))) { 0 => {  x_38 } 1 => { let x_39: lean_obj::Obj = x_38.ctor().expect("a constructor").field(
        0).clone(); let jp_6 = |mut x_40: lean_obj::Obj, x_41: u8| { let x_42: lean_obj::Obj = lean_obj::Obj::new_ctor(2,
        [x_35.clone(), x_39.clone()], 0).finish(); let jp_7 = |x_43: lean_obj::Obj| {  x_43 };
        match x_41 as usize { 0 => { x_40.make_mut().expect("a constructor").set(0, x_42.clone()); jp_7(
        x_40.clone()) } 1 => { let x_44: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_42.clone()], 0).finish(); jp_7(
        x_44.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_45: u8 = u8::from(
        !x_38.is_exclusive()); match x_45 as usize { 0 => {  jp_6(x_38.clone(), x_45) } 1 => {  jp_6(lean_obj::Obj::boxed(
        0), x_45) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_46: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let x_47: lean_obj::Obj = lean_obj::Obj::boxed(0); let x_48: lean_obj::Obj = call_l_lean_json_parsectorfields(
        x_2.clone(), &x_11, x_46.clone(), x_47.clone()); match x_48.unbox().unwrap_or_else(|| usize::from(
        x_48.tag().expect("an object"))) { 0 => { let x_49: lean_obj::Obj = x_48.ctor().expect("a constructor").field(
        0).clone(); let jp_8 = |x_50: lean_obj::Obj, x_51: u8| { let jp_9 = |x_52: lean_obj::Obj| {  x_52 };
        match x_51 as usize { 0 => {  jp_9(x_50.clone()) } 1 => { let x_53: lean_obj::Obj = lean_obj::Obj::new_ctor(0,
        [x_49.clone()], 0).finish(); jp_9(x_53.clone()) } _ => unreachable!("a constructor the case lists") } };
        let x_54: u8 = u8::from(!x_48.is_exclusive()); match x_54 as usize { 0 => {  jp_8(x_48.clone(),
        x_54) } 1 => {  jp_8(lean_obj::Obj::boxed(0), x_54) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_55: lean_obj::Obj = x_48.ctor().expect("a constructor").field(
        0).clone(); let x_56: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_57: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_56)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_55)).get(i as usize)).cloned().unwrap_or_else(|| std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_8).clone());
        let x_58: lean_obj::Obj = call_l_lean_json_getstr_x3f(x_57.clone()); match x_58.unbox().unwrap_or_else(
        || usize::from(x_58.tag().expect("an object"))) { 0 => { let x_59: lean_obj::Obj = x_58.ctor().expect(
        "a constructor").field(0).clone(); let jp_10 = |x_60: lean_obj::Obj,
        x_61: u8| { let jp_11 = |x_62: lean_obj::Obj| {  x_62 }; match x_61 as usize { 0 => {  jp_11(
        x_60.clone()) } 1 => { let x_63: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_59.clone()], 0).finish(); jp_11(
        x_63.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_64: u8 = u8::from(
        !x_58.is_exclusive()); match x_64 as usize { 0 => {  jp_10(x_58.clone(), x_64) } 1 => {  jp_10(
        lean_obj::Obj::boxed(0), x_64) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_65: lean_obj::Obj = x_58.ctor().expect("a constructor").field(
        0).clone(); let jp_12 = |x_66: lean_obj::Obj,
        x_67: u8| { let jp_13 = |x_68: lean_obj::Obj| { let jp_14 = |x_69: lean_obj::Obj| {  x_69 };
        match x_67 as usize { 0 => { let mut x_66 = x_66.clone(); x_66.make_mut().expect("a constructor").set(0,
        x_68.clone()); jp_14(x_66.clone()) } 1 => { let x_70: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_68.clone()],
        0).finish(); jp_14(x_70.clone()) } _ => unreachable!("a constructor the case lists") } };
        match x_7 as usize { 0 => { let mut x_6 = x_6.clone(); { let c = x_6.ctor().expect("a constructor"); let shape = (
        c.num_objs(), c.scalar_size()); assert!([(0, 0), (1, 0)].contains(&shape), "a reused cell of another layout");
        x_6.make_mut().expect("a constructor").set_tag(0, shape.0, shape.1); } x_6.make_mut().expect("a constructor").set(
        0, x_65.clone()); jp_13(x_6.clone()) } 1 => { let x_71: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_65.clone()],
        0).finish(); jp_13(x_71.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_72: u8 = u8::from(
        !x_58.is_exclusive()); match x_72 as usize { 0 => {  jp_12(x_58.clone(), x_72) } 1 => {  jp_12(
        lean_obj::Obj::boxed(0), x_72) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_73: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let x_74: lean_obj::Obj = lean_obj::Obj::boxed(0); let x_75: lean_obj::Obj = call_l_lean_json_parsectorfields(
        x_2.clone(), &x_9, x_73.clone(), x_74.clone()); match x_75.unbox().unwrap_or_else(|| usize::from(
        x_75.tag().expect("an object"))) { 0 => { let x_76: lean_obj::Obj = x_75.ctor().expect("a constructor").field(
        0).clone(); let jp_15 = |x_77: lean_obj::Obj, x_78: u8| { let jp_16 = |x_79: lean_obj::Obj| {  x_79 };
        match x_78 as usize { 0 => {  jp_16(x_77.clone()) } 1 => { let x_80: lean_obj::Obj = lean_obj::Obj::new_ctor(0,
        [x_76.clone()], 0).finish(); jp_16(x_80.clone()) } _ => unreachable!("a constructor the case lists") } };
        let x_81: u8 = u8::from(!x_75.is_exclusive()); match x_81 as usize { 0 => {  jp_15(x_75.clone(),
        x_81) } 1 => {  jp_15(lean_obj::Obj::boxed(0), x_81) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_82: lean_obj::Obj = x_75.ctor().expect("a constructor").field(
        0).clone(); let x_83: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_widget_instfromjsontaggedtext_fromjson_redarg_1(x_1.clone()));
        let x_84: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_85: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_84)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_82)).get(i as usize)).cloned().unwrap_or_else(|| std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_8).clone());
        let x_86: lean_obj::Obj = { let (i1_1, i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (x_83.clone(), x_85.clone(),);
        let i1_3: lean_obj::Obj = K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__9.get().clone();
        match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 4 => { let i1_4: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(0).clone();
        let i1_5: usize = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_4)).len(); let i1_6: usize = 0usize;
        let i1_7: lean_obj::Obj = call_l_private_init_data_array_basic_0_array_mapmunsafe_map(lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0), lean_obj::Obj::boxed(0), i1_3.clone(), i1_1.clone(), i1_5, i1_6, i1_4.clone());
        i1_7 } _ => { let i1_8: lean_obj::Obj = K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__10.get().clone();
        let i1_9: lean_obj::Obj = lean_obj::Obj::boxed(80); let i1_10: lean_obj::Obj = call_l_lean_json_pretty(
        i1_2.clone(), &i1_9); let i1_11: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_8)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_10)).as_str()].concat()));
        let i1_12: lean_obj::Obj = K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__11.get().clone();
        let i1_13: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_11)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_12)).as_str()].concat())); let i1_14: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i1_13.clone()], 0).finish();
        i1_14 } } }; match x_86.unbox().unwrap_or_else(|| usize::from(x_86.tag().expect(
        "an object"))) { 0 => { let x_87: lean_obj::Obj = x_86.ctor().expect("a constructor").field(0).clone();
        let jp_17 = |x_88: lean_obj::Obj, x_89: u8| { let jp_18 = |x_90: lean_obj::Obj| {  x_90 };
        match x_89 as usize { 0 => {  jp_18(x_88.clone()) } 1 => { let x_91: lean_obj::Obj = lean_obj::Obj::new_ctor(0,
        [x_87.clone()], 0).finish(); jp_18(x_91.clone()) } _ => unreachable!("a constructor the case lists") } };
        let x_92: u8 = u8::from(!x_86.is_exclusive()); match x_92 as usize { 0 => {  jp_17(x_86.clone(),
        x_92) } 1 => {  jp_17(lean_obj::Obj::boxed(0), x_92) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_93: lean_obj::Obj = x_86.ctor().expect("a constructor").field(
        0).clone(); let jp_19 = |x_94: lean_obj::Obj,
        x_95: u8| { let jp_20 = |x_96: lean_obj::Obj| { let jp_21 = |x_97: lean_obj::Obj| {  x_97 };
        match x_95 as usize { 0 => { let mut x_94 = x_94.clone(); x_94.make_mut().expect("a constructor").set(0,
        x_96.clone()); jp_21(x_94.clone()) } 1 => { let x_98: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_96.clone()],
        0).finish(); jp_21(x_98.clone()) } _ => unreachable!("a constructor the case lists") } };
        match x_7 as usize { 0 => { let mut x_6 = x_6.clone(); x_6.make_mut().expect("a constructor").set(0,
        x_93.clone()); jp_20(x_6.clone()) } 1 => { let x_99: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_93.clone()],
        0).finish(); jp_20(x_99.clone()) } _ => unreachable!("a constructor the case lists") } };
        let x_100: u8 = u8::from(!x_86.is_exclusive()); match x_100 as usize { 0 => {  jp_19(x_86.clone(),
        x_100) } 1 => {  jp_19(lean_obj::Obj::boxed(0), x_100) } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
        let x_101: u8 = u8::from(!x_3.is_exclusive()); match x_101 as usize { 0 => {  jp_1(x_3.clone(),
        x_101) } 1 => {  jp_1(lean_obj::Obj::boxed(0), x_101) } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") }
}
/// `Lean.Widget.instReprTaggedText`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Widget.instReprTaggedText", erased = [0], red_arg(x1), types(x1 = "lean_types::init::data::repr::Repr<lean_obj::Obj>"))]
pub fn lean_widget_inst_repr_tagged_text<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_widget_instreprtaggedtext_repr_boxed_2(
        lean_obj::Obj::boxed(0), x_2.clone()));
    x_3
}
/// `Lean.Widget.instToJsonTaggedText`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Widget.instToJsonTaggedText", erased = [0], red_arg(x1), types(x1 = "lean_types::lean::data::json::from_to_json::basic::ToJson<lean_obj::Obj>"))]
pub fn lean_widget_inst_to_json_tagged_text<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_widget_insttojsontaggedtext_tojson_2(
        lean_obj::Obj::boxed(0), x_2.clone()));
    x_3
}
/// `Lean.Widget.instToJsonTaggedText.toJson._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Widget.instToJsonTaggedText.toJson._redArg",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj")
)]
pub fn lean_widget_inst_to_json_tagged_text_to_json_red_arg<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: A1,
        x_2: A2) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 0 => { let x_3: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let jp_1 = |mut x_4: lean_obj::Obj,
        x_5: u8| { let x_6: lean_obj::Obj = K_L_LEAN_WIDGET_INSTFROMJSONTAGGEDTEXT_FROMJSON___REDARG___CLOSED__3.get().clone();
        let jp_2 = |x_7: lean_obj::Obj| { let x_8: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_6.clone(), x_7.clone()],
        0).finish(); let x_9: lean_obj::Obj = lean_obj::Obj::boxed(0); let x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(
        1, [x_8.clone(), x_9.clone()], 0).finish(); let x_11: lean_obj::Obj = call_l_lean_json_mkobj(&x_10); x_11 };
        match x_5 as usize { 0 => { x_4.make_mut().expect("a constructor").set_tag(3, 1, 0); jp_2(
        x_4.clone()) } 1 => { let x_12: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_3.clone()], 0).finish(); jp_2(
        x_12.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_13: u8 = u8::from(
        !x_2.is_exclusive()); match x_13 as usize { 0 => {  jp_1(x_2.clone(), x_13) } 1 => {  jp_1(lean_obj::Obj::boxed(
        0), x_13) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_14: lean_obj::Obj = x_2.ctor().expect("a constructor").field(
        0).clone(); let x_15: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_widget_insttojsontaggedtext_tojson_redarg_1(x_1.clone()));
        let x_16: lean_obj::Obj = K_L_LEAN_WIDGET_INSTFROMJSONTAGGEDTEXT_FROMJSON___REDARG___CLOSED__2.get().clone();
        let x_17: lean_obj::Obj = { let (i1_1, i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (x_15.clone(), x_14.clone(),);
        let i1_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_array_tojson_redarg_lam_0_1(i1_1.clone()));
        let i1_4: lean_obj::Obj = K_L_LEAN_ARRAY_TOJSON___REDARG___CLOSED__9.get().clone();
        let i1_5: usize = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_2)).len(); let i1_6: usize = 0usize;
        let i1_7: lean_obj::Obj = call_l_private_init_data_array_basic_0_array_mapmunsafe_map(lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0), lean_obj::Obj::boxed(0), i1_4.clone(), i1_3.clone(), i1_5, i1_6, i1_2.clone());
        let i1_8: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_7.clone()], 0).finish(); i1_8 };
        let x_18: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_16.clone(), x_17.clone()], 0).finish();
        let x_19: lean_obj::Obj = lean_obj::Obj::boxed(0); let x_20: lean_obj::Obj = lean_obj::Obj::new_ctor(1,
        [x_18.clone(), x_19.clone()], 0).finish(); let x_21: lean_obj::Obj = call_l_lean_json_mkobj(&x_20);
        x_21 } 2 => { let x_22: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let x_23: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone();
        let jp_3 = |mut x_24: lean_obj::Obj,
        x_25: u8| { let x_26: lean_obj::Obj = K_L_LEAN_WIDGET_INSTFROMJSONTAGGEDTEXT_FROMJSON___REDARG___CLOSED__4.get().clone();
        let x_27: lean_obj::Obj = <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&x_1.clone()).apply(
        vec![x_22.clone()]); let x_28: lean_obj::Obj = call_l_lean_widget_insttojsontaggedtext_tojson_redarg(x_1.clone(),
        x_23.clone()); let _x_29: lean_obj::Obj = lean_obj::Obj::boxed(2);
        let x_30: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let x_31: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_30.clone()).push(x_27.clone()));
        let x_32: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_31.clone()).push(x_28.clone()));
        let x_33: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_32.clone()], 0).finish();
        let jp_4 = |x_34: lean_obj::Obj| { let x_35: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_36: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_34.clone(), x_35.clone()], 0).finish();
        let x_37: lean_obj::Obj = call_l_lean_json_mkobj(&x_36); x_37 };
        match x_25 as usize { 0 => { { let c = x_24.ctor().expect("a constructor"); let shape = (c.num_objs(),
        c.scalar_size()); assert!([(0, 0), (2, 0)].contains(&shape), "a reused cell of another layout");
        x_24.make_mut().expect("a constructor").set_tag(0, shape.0, shape.1); } x_24.make_mut().expect(
        "a constructor").set(1, x_33.clone()); x_24.make_mut().expect("a constructor").set(0, x_26.clone()); jp_4(
        x_24.clone()) } 1 => { let x_38: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_26.clone(), x_33.clone()],
        0).finish(); jp_4(x_38.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_39: u8 = u8::from(
        !x_2.is_exclusive()); match x_39 as usize { 0 => {  jp_3(x_2.clone(), x_39) } 1 => {  jp_3(lean_obj::Obj::boxed(
        0), x_39) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
}
lean_obj::import! {
    fn call_l_lean_json_getstr_x3f(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Json_getStr_x3f";
    fn call_l_lean_json_gettag_x3f(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Json_getTag_x3f";
    fn call_l_lean_json_mkobj(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Json_mkObj";
    fn call_l_lean_json_parsectorfields(a0: lean_obj::Obj, a1: &lean_obj::Obj, a2: lean_obj::Obj,
        a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Json_parseCtorFields";
    fn call_l_lean_json_pretty(a0: lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Json_pretty";
    fn call_l_lean_widget_instfromjsontaggedtext_fromjson_redarg(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg";
    fn call_l_lean_widget_insttojsontaggedtext_tojson_redarg(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Widget_instToJsonTaggedText_toJson___redArg";
    fn call_l_private_init_data_array_basic_0_array_mapmunsafe_map(a0: lean_obj::Obj, a1: lean_obj::Obj,
        a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj, a5: usize, a6: usize,
        a7: lean_obj::Obj) -> lean_obj::Obj = "l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map";
    pap fn pap_l_except_bind_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Except_bind" / 5;
    pap fn pap_l_except_instmonad_redarg_lam_0_0() -> lean_obj::closure::Closure = "l_Except_instMonad___redArg___lam__0" / 4;
    pap fn pap_l_except_instmonad_redarg_lam_1_0() -> lean_obj::closure::Closure = "l_Except_instMonad___redArg___lam__1" / 4;
    pap fn pap_l_except_instmonad_redarg_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Except_instMonad___redArg___lam__2___boxed" / 4;
    pap fn pap_l_except_instmonad_redarg_lam_3_0() -> lean_obj::closure::Closure = "l_Except_instMonad___redArg___lam__3" / 4;
    pap fn pap_l_except_map_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Except_map" / 5;
    pap fn pap_l_except_pure_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Except_pure" / 3;
    pap fn pap_l_id_instmonad_lam_0_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__0" / 4;
    pap fn pap_l_id_instmonad_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__1___boxed" / 4;
    pap fn pap_l_id_instmonad_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__2___boxed" / 2;
    pap fn pap_l_id_instmonad_lam_3_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__3" / 4;
    pap fn pap_l_id_instmonad_lam_4_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__4___boxed" / 4;
    pap fn pap_l_id_instmonad_lam_5_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__5___boxed" / 4;
    pap fn pap_l_id_instmonad_lam_6_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__6" / 4;
    pap fn pap_l_lean_array_tojson_redarg_lam_0_1(
        a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Array_toJson___redArg___lam__0" / 2;
    pap fn pap_l_lean_widget_instbeqtaggedtext_beq_boxed_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Widget_instBEqTaggedText_beq___boxed" / 4;
    pap fn pap_l_lean_widget_instfromjsontaggedtext_fromjson_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Widget_instFromJsonTaggedText_fromJson" / 3;
    pap fn pap_l_lean_widget_instfromjsontaggedtext_fromjson_redarg_1(
        a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Widget_instFromJsonTaggedText_fromJson___redArg" / 2;
    pap fn pap_l_lean_widget_instreprtaggedtext_repr_boxed_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Widget_instReprTaggedText_repr___boxed" / 4;
    pap fn pap_l_lean_widget_insttojsontaggedtext_tojson_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Widget_instToJsonTaggedText_toJson" / 3;
    pap fn pap_l_lean_widget_insttojsontaggedtext_tojson_redarg_1(
        a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Widget_instToJsonTaggedText_toJson___redArg" / 2;
}
lean_types::lean_items! {
/// `Lean.Array.fromJson?._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_except_instmonad_redarg_lam_0_0());
    x_1
});
/// `Lean.Array.fromJson?._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_except_instmonad_redarg_lam_1_0());
    x_1
});
/// `Lean.Array.fromJson?._redArg._closed_10`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__10: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("expected JSON array, got '"));
    x_1
});
/// `Lean.Array.fromJson?._redArg._closed_11`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__11: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("'"));
    x_1
});
/// `Lean.Array.fromJson?._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_except_instmonad_redarg_lam_2_boxed_0());
    x_1
});
/// `Lean.Array.fromJson?._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_except_instmonad_redarg_lam_3_0());
    x_1
});
/// `Lean.Array.fromJson?._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_except_map_1(lean_obj::Obj::boxed(0)));
    x_1
});
/// `Lean.Array.fromJson?._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__4.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Array.fromJson?._redArg._closed_6`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_except_pure_1(lean_obj::Obj::boxed(0)));
    x_1
});
/// `Lean.Array.fromJson?._redArg._closed_7`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__3.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__1.get().clone();
    let x_4: lean_obj::Obj = K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__6.get().clone();
    let x_5: lean_obj::Obj = K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__5.get().clone();
    let x_6: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()],
        0).finish();
    x_6
});
/// `Lean.Array.fromJson?._redArg._closed_8`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_except_bind_1(lean_obj::Obj::boxed(0)));
    x_1
});
/// `Lean.Array.fromJson?._redArg._closed_9`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__9: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__8.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_ARRAY_FROMJSON_X3F___REDARG___CLOSED__7.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Array.toJson._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_TOJSON___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_id_instmonad_lam_0_0());
    x_1
});
/// `Lean.Array.toJson._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_TOJSON___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_id_instmonad_lam_1_boxed_0());
    x_1
});
/// `Lean.Array.toJson._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_TOJSON___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_id_instmonad_lam_2_boxed_0());
    x_1
});
/// `Lean.Array.toJson._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_TOJSON___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_id_instmonad_lam_3_0());
    x_1
});
/// `Lean.Array.toJson._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_TOJSON___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_id_instmonad_lam_4_boxed_0());
    x_1
});
/// `Lean.Array.toJson._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_TOJSON___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_id_instmonad_lam_5_boxed_0());
    x_1
});
/// `Lean.Array.toJson._redArg._closed_6`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_TOJSON___REDARG___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_id_instmonad_lam_6_0());
    x_1
});
/// `Lean.Array.toJson._redArg._closed_7`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_TOJSON___REDARG___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LEAN_ARRAY_TOJSON___REDARG___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_ARRAY_TOJSON___REDARG___CLOSED__0.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Array.toJson._redArg._closed_8`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_TOJSON___REDARG___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LEAN_ARRAY_TOJSON___REDARG___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_ARRAY_TOJSON___REDARG___CLOSED__4.get().clone();
    let x_3: lean_obj::Obj = K_L_LEAN_ARRAY_TOJSON___REDARG___CLOSED__3.get().clone();
    let x_4: lean_obj::Obj = K_L_LEAN_ARRAY_TOJSON___REDARG___CLOSED__2.get().clone();
    let x_5: lean_obj::Obj = K_L_LEAN_ARRAY_TOJSON___REDARG___CLOSED__7.get().clone();
    let x_6: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()],
        0).finish();
    x_6
});
/// `Lean.Array.toJson._redArg._closed_9`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_TOJSON___REDARG___CLOSED__9: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LEAN_ARRAY_TOJSON___REDARG___CLOSED__6.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_ARRAY_TOJSON___REDARG___CLOSED__8.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Widget.instFromJsonTaggedText.fromJson._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_WIDGET_INSTFROMJSONTAGGEDTEXT_FROMJSON___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("no inductive tag found"));
    x_1
});
/// `Lean.Widget.instFromJsonTaggedText.fromJson._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_WIDGET_INSTFROMJSONTAGGEDTEXT_FROMJSON___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_WIDGET_INSTFROMJSONTAGGEDTEXT_FROMJSON___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Widget.instFromJsonTaggedText.fromJson._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_WIDGET_INSTFROMJSONTAGGEDTEXT_FROMJSON___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("append"));
    x_1
});
/// `Lean.Widget.instFromJsonTaggedText.fromJson._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_WIDGET_INSTFROMJSONTAGGEDTEXT_FROMJSON___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("text"));
    x_1
});
/// `Lean.Widget.instFromJsonTaggedText.fromJson._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_WIDGET_INSTFROMJSONTAGGEDTEXT_FROMJSON___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("tag"));
    x_1
});
/// `Lean.Widget.instFromJsonTaggedText.fromJson._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L_LEAN_WIDGET_INSTFROMJSONTAGGEDTEXT_FROMJSON___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("no inductive constructor matched"));
    x_1
});
/// `Lean.Widget.instFromJsonTaggedText.fromJson._redArg._closed_6`, a closed term the lambdas read, built once.
static K_L_LEAN_WIDGET_INSTFROMJSONTAGGEDTEXT_FROMJSON___REDARG___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_WIDGET_INSTFROMJSONTAGGEDTEXT_FROMJSON___REDARG___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Widget.instInhabitedTaggedText.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_WIDGET_INSTINHABITEDTAGGEDTEXT_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_WIDGET_INSTINHABITEDTAGGEDTEXT_DEFAULT___REDARG___CLOSED__1.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Widget.instInhabitedTaggedText.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_WIDGET_INSTINHABITEDTAGGEDTEXT_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(""));
    x_1
});
/// `Lean.Widget.instInhabitedTaggedText.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_WIDGET_INSTINHABITEDTAGGEDTEXT_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_WIDGET_INSTINHABITEDTAGGEDTEXT_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_2
});
}

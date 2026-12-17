//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};
#[allow(unused_imports)]
use slean_lean::data::derive_rt::{Rt, except};

lean_types::lean_items! {
/// `Lake.instDecidableEqBuildKey`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.instDecidableEqBuildKey",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj")
)]
pub fn lake_inst_decidable_eq_build_key<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1, x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: u8 = call_l_lake_instdecidableeqbuildkey_deceq(x_1, x_2);
    (x_3) != 0
}
}
lean_obj::import! {
    fn call_l_lake_instdecidableeqbuildkey_deceq(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj) -> u8 = "l_Lake_instDecidableEqBuildKey_decEq";
}

lean_types::lean_items! {
/// `Lake.instDecidableEqGlob`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.instDecidableEqGlob",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj")
)]
pub fn lake_inst_decidable_eq_glob<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1, x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: u8 = call_l_lake_instdecidableeqglob_deceq(x_1, x_2);
    (x_3) != 0
}
}
lean_obj::import! {
    fn call_l_lake_instdecidableeqglob_deceq(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj) -> u8 = "l_Lake_instDecidableEqGlob_decEq";
}

lean_types::lean_items! {
/// `Lake.Toml.instDecidableEqDateTime`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.Toml.instDecidableEqDateTime",
    boxed,
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj")
)]
pub fn lake_toml_inst_decidable_eq_date_time<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: A1, x_2: A2) -> bool {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: u8 = call_l_lake_toml_instdecidableeqdatetime_deceq(x_1.clone(), x_2.clone());
    (x_3) != 0
}
/// `Lake.Toml.instDecidableEqTime`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.Toml.instDecidableEqTime",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj")
)]
pub fn lake_toml_inst_decidable_eq_time<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1, x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: u8 = call_l_lake_toml_instdecidableeqtime_deceq(x_1, x_2);
    (x_3) != 0
}
}
lean_obj::import! {
    fn call_l_lake_toml_instdecidableeqdatetime_deceq(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> u8 = "l_Lake_Toml_instDecidableEqDateTime_decEq";
    fn call_l_lake_toml_instdecidableeqtime_deceq(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj) -> u8 = "l_Lake_Toml_instDecidableEqTime_decEq";
}

lean_types::lean_items! {
/// `Lake.Toml.instBEqValue`, from its IR.
#[lean_obj::lean_export("Lake.Toml.instBEqValue", module = "Lake.Toml.Data.Value")]
pub fn lake_toml_inst_beq_value() -> lean_obj::Obj {
    K_L_LAKE_TOML_INSTBEQVALUE.get().clone()
}
/// `Lake.Toml.instBEqValue.beq`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.Toml.instBEqValue.beq",
    boxed,
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj")
)]
pub fn lake_toml_inst_beq_value_beq<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: A1, x_2: A2) -> bool {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    (match x_1.unbox().unwrap_or_else(|| usize::from(x_1.tag().expect(
        "an object"))) { 0 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 0 => { let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let x_4: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
        let x_5: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let x_6: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone();
        let x_7: u8 = call_l_lean_syntax_structeq(&x_3, &x_5);
        match x_7 as usize { 0 => {  x_7 } 1 => { let x_8: u8 = u8::from(<lean_obj::LString as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4)).as_str() == <lean_obj::LString as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6)).as_str()); x_8 } _ => unreachable!(
        "a constructor the case lists") } } _ => { let x_9: u8 = 0u8; x_9 } } } 1 => {  match x_2.unbox().unwrap_or_else(
        || usize::from(x_2.tag().expect("an object"))) { 1 => { let x_10: lean_obj::Obj = x_1.ctor().expect(
        "a constructor").field(0).clone(); let x_11: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
        let x_12: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let x_13: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone();
        let x_14: u8 = call_l_lean_syntax_structeq(&x_10, &x_12);
        match x_14 as usize { 0 => {  x_14 } 1 => { let x_15: u8 = u8::from(<lean_obj::Int as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_11)) == <lean_obj::Int as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_13))); x_15 } _ => unreachable!(
        "a constructor the case lists") } } _ => { let x_16: u8 = 0u8;
        x_16 } } } 2 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 2 => { let x_17: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let x_18: f64 = x_1.ctor().expect("a constructor").f64(0); let x_19: lean_obj::Obj = x_2.ctor().expect(
        "a constructor").field(0).clone(); let x_20: f64 = x_2.ctor().expect("a constructor").f64(0);
        let x_21: u8 = call_l_lean_syntax_structeq(&x_17, &x_19);
        match x_21 as usize { 0 => {  x_21 } 1 => { let x_22: u8 = u8::from(x_18 == x_20); x_22 } _ => unreachable!(
        "a constructor the case lists") } } _ => { let x_23: u8 = 0u8;
        x_23 } } } 3 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 3 => { let x_24: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let x_25: u8 = x_1.ctor().expect("a constructor").u8(0); let x_26: lean_obj::Obj = x_2.ctor().expect(
        "a constructor").field(0).clone(); let x_27: u8 = x_2.ctor().expect("a constructor").u8(0);
        let x_28: u8 = call_l_lean_syntax_structeq(&x_24, &x_26);
        match x_28 as usize { 0 => {  x_28 } 1 => {  match x_27 as usize { 0 => {  match x_25 as usize { 0 => {  x_28 } 1 => {  x_27 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  x_25 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => { let x_29: u8 = 0u8;
        x_29 } } } 4 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 4 => { let x_30: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let x_31: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
        let x_32: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let x_33: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone();
        let x_34: u8 = call_l_lean_syntax_structeq(&x_30, &x_32);
        match x_34 as usize { 0 => {  x_34 } 1 => { let x_35: u8 = call_l_lake_toml_instdecidableeqdatetime_deceq(
        x_31.clone(), x_33.clone()); x_35 } _ => unreachable!(
        "a constructor the case lists") } } _ => { let x_36: u8 = 0u8;
        x_36 } } } 5 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 5 => { let x_37: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let x_38: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
        let x_39: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let x_40: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone();
        let x_41: u8 = call_l_lean_syntax_structeq(&x_37, &x_39);
        match x_41 as usize { 0 => {  x_41 } 1 => { let x_42: lean_obj::Obj = lean_obj::Value::into_obj(
        lean_obj::Nat::from_u64(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_38)).len() as u64));
        let x_43: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_40)).len() as u64)); let x_44: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_42)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_43)));
        match x_44 as usize { 0 => {  x_44 } 1 => { let x_45: u8 = call_l_array_iseqvaux_at_00lake_toml_instbeqvalue_beq_spec_0_redarg(
        &x_38, &x_40, x_42.clone()); x_45 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => { let x_46: u8 = 0u8;
        x_46 } } } 6 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 6 => { let x_47: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let x_48: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
        let x_49: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let x_50: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone();
        let x_51: u8 = call_l_lean_syntax_structeq(&x_47, &x_49);
        match x_51 as usize { 0 => {  x_51 } 1 => { let x_52: u8 = { let (i1_1, i1_2,): (lean_obj::Obj,
        lean_obj::Obj,) = (x_48.clone(), x_50.clone(),); let i1_3: lean_obj::Obj = i1_1.ctor().expect(
        "a constructor").field(0).clone(); let i1_4: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(0).clone();
        let i1_5: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_3)).len() as u64)); let i1_6: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_4)).len() as u64)); let i1_7: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_5)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_6)));
        match i1_7 as usize { 0 => {  i1_7 } 1 => { let i1_8: u8 = call_l_array_iseqvaux_at_00lake_toml_rbdict_beq_at_00lake_toml_instbeqvalue_beq_spec_1_spec_1_redarg(
        &i1_3, &i1_4, i1_5.clone()); i1_8 } _ => unreachable!("a constructor the case lists") } };
        x_52 } _ => unreachable!("a constructor the case lists") } } _ => { let x_53: u8 = 0u8;
        x_53 } } } _ => unreachable!("a constructor the case lists") }) != 0
}
/// `Array.isEqvAux._at_.Lake.Toml.RBDict.beq._at_.Lake.Toml.instBEqValue.beq.spec_1.spec_1._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Array.isEqvAux._at_.Lake.Toml.RBDict.beq._at_.Lake.Toml.instBEqValue.beq.spec_1.spec_1._redArg",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn array_is_eqv_aux_at_lake_toml_rbdict_beq_at_lake_toml_inst_beq_value_beq_spec_1_spec_1_red_arg<A1: lean_obj::Value,
        A2: lean_obj::Value, A3: lean_obj::Value>(x_1: &A1, x_2: &A2, x_3: A3) -> u8 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_5: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_3)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4)));
    match x_5 as usize { 1 => {  x_5 } 0 => { let x_6: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let x_7: lean_obj::Obj = lean_obj::Value::into_obj(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3)).sub(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6))));
        let x_8: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).get(i as usize)).expect("an index in bounds").clone(); let x_9: lean_obj::Obj = x_8.ctor().expect(
        "a constructor").field(0).clone(); let x_10: lean_obj::Obj = x_8.ctor().expect("a constructor").field(1).clone();
        let x_11: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_2)).get(i as usize)).expect("an index in bounds").clone(); let x_12: lean_obj::Obj = x_11.ctor().expect(
        "a constructor").field(0).clone(); let x_13: lean_obj::Obj = x_11.ctor().expect("a constructor").field(1).clone();
        let x_14: u8 = u8::from(lean_types::derive::BEq::beq(
        <lean_types::init::prelude::Name as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_9)), <lean_types::init::prelude::Name as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_12))));
        match x_14 as usize { 0 => {  x_14 } 1 => { let x_15: u8 = call_l_lake_toml_instbeqvalue_beq(x_10.clone(),
        x_13.clone()); match x_15 as usize { 0 => {  x_15 } 1 => { let x_16: u8 = { let (i1_1, i1_2, i1_3,): (
        lean_obj::Obj, lean_obj::Obj, lean_obj::Obj,) = (x_1.clone(), x_2.clone(), x_7.clone(),);
        let i1_4: lean_obj::Obj = lean_obj::Obj::boxed(0); let i1_5: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_3)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_4)));
        match i1_5 as usize { 1 => {  i1_5 } 0 => { let i1_6: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let i1_7: lean_obj::Obj = lean_obj::Value::into_obj(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_3)).sub(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_6))));
        let i1_8: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_7)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_1)).get(i as usize)).expect("an index in bounds").clone(); let i1_9: lean_obj::Obj = i1_8.ctor().expect(
        "a constructor").field(0).clone(); let i1_10: lean_obj::Obj = i1_8.ctor().expect("a constructor").field(
        1).clone(); let i1_11: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_7)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_2)).get(i as usize)).expect("an index in bounds").clone(); let i1_12: lean_obj::Obj = i1_11.ctor().expect(
        "a constructor").field(0).clone(); let i1_13: lean_obj::Obj = i1_11.ctor().expect("a constructor").field(
        1).clone(); let i1_14: u8 = u8::from(lean_types::derive::BEq::beq(
        <lean_types::init::prelude::Name as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_9)), <lean_types::init::prelude::Name as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_12))));
        match i1_14 as usize { 0 => {  i1_14 } 1 => { let i1_15: u8 = call_l_lake_toml_instbeqvalue_beq(i1_10.clone(),
        i1_13.clone());
        match i1_15 as usize { 0 => {  i1_15 } 1 => { let i1_16: u8 = call_l_array_iseqvaux_at_00lake_toml_rbdict_beq_at_00lake_toml_instbeqvalue_beq_spec_1_spec_1_redarg(
        &i1_1, &i1_2, i1_7.clone()); i1_16 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
        x_16 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") }
}
/// `Array.isEqvAux._at_.Lake.Toml.instBEqValue.beq.spec_0._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Array.isEqvAux._at_.Lake.Toml.instBEqValue.beq.spec_0._redArg",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn array_is_eqv_aux_at_lake_toml_inst_beq_value_beq_spec_0_red_arg<A1: lean_obj::Value, A2: lean_obj::Value,
        A3: lean_obj::Value>(x_1: &A1, x_2: &A2, x_3: A3) -> u8 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_5: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_3)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4)));
    match x_5 as usize { 1 => {  x_5 } 0 => { let x_6: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let x_7: lean_obj::Obj = lean_obj::Value::into_obj(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3)).sub(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6))));
        let x_8: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).get(i as usize)).expect("an index in bounds").clone();
        let x_9: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_2)).get(i as usize)).expect("an index in bounds").clone(); let x_10: u8 = call_l_lake_toml_instbeqvalue_beq(
        x_8.clone(), x_9.clone());
        match x_10 as usize { 0 => {  x_10 } 1 => { let x_11: u8 = call_l_array_iseqvaux_at_00lake_toml_instbeqvalue_beq_spec_0_redarg(
        x_1, x_2, x_7.clone()); x_11 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
}
lean_obj::import! {
    fn call_l_array_iseqvaux_at_00lake_toml_instbeqvalue_beq_spec_0_redarg(a0: &lean_obj::Obj, a1: &lean_obj::Obj,
        a2: lean_obj::Obj) -> u8 = "l_Array_isEqvAux___at___00Lake_Toml_instBEqValue_beq_spec__0___redArg";
    fn call_l_array_iseqvaux_at_00lake_toml_rbdict_beq_at_00lake_toml_instbeqvalue_beq_spec_1_spec_1_redarg(
        a0: &lean_obj::Obj, a1: &lean_obj::Obj,
        a2: lean_obj::Obj) -> u8 = "l_Array_isEqvAux___at___00Lake_Toml_RBDict_beq___at___00Lake_Toml_instBEqValue_beq_spec__1_spec__1___redArg";
    fn call_l_lake_toml_instbeqvalue_beq(a0: lean_obj::Obj, a1: lean_obj::Obj) -> u8 = "l_Lake_Toml_instBEqValue_beq";
    fn call_l_lean_syntax_structeq(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> u8 = "l_Lean_Syntax_structEq";
    pap fn pap_l_lake_toml_instbeqvalue_beq_boxed_0() -> lean_obj::closure::Closure = "l_Lake_Toml_instBEqValue_beq___boxed" / 2;
}
lean_types::lean_items! {
/// `Lake.Toml.instBEqValue`, a closed term the lambdas read, built once.
static K_L_LAKE_TOML_INSTBEQVALUE: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_TOML_INSTBEQVALUE___CLOSED__0.get().clone();
    x_1
});
/// `Lake.Toml.instBEqValue._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_TOML_INSTBEQVALUE___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lake_toml_instbeqvalue_beq_boxed_0());
    x_1
});
}

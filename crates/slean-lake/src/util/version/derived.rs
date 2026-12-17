//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};
#[allow(unused_imports)]
use slean_lean::data::derive_rt::{Rt, except};

lean_types::lean_items! {
lean_types::lean_elim! {
    /// `Lake.ToolchainVer.pr.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lake.ToolchainVer.pr.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_obj::Obj", x3 = "lean_obj::Obj"))] pub fn lake_toolchain_ver_pr_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    1 => (0, 1), 2 => (0), _ => (0)
}
lean_types::lean_elim! {
    /// `Lake.ToolchainVer.ctorElim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lake.ToolchainVer.ctorElim", erased = [0, 3], boxed, red_arg(x2, x4), types(x1 = "&lean_obj::Nat", x2 = "lean_obj::Obj", x4 = "lean_obj::Obj"))] pub fn lake_toolchain_ver_ctor_elim<A2, A3, A5>(_x_2: &A2, x_3: A3, x_5: A5);
    case x_3 owned, k x_5 owned;
    1 => (0, 1), 2 => (0), _ => (0)
}
lean_types::lean_elim! {
    /// `Lake.ToolchainVer.other.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lake.ToolchainVer.other.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_obj::Obj", x3 = "lean_obj::Obj"))] pub fn lake_toolchain_ver_other_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    1 => (0, 1), 2 => (0), _ => (0)
}
lean_types::lean_elim! {
    /// `Lake.ToolchainVer.release.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lake.ToolchainVer.release.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_obj::Obj", x3 = "lean_obj::Obj"))] pub fn lake_toolchain_ver_release_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    1 => (0, 1), 2 => (0), _ => (0)
}
lean_types::lean_elim! {
    /// `Lake.ToolchainVer.nightly.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lake.ToolchainVer.nightly.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_obj::Obj", x3 = "lean_obj::Obj"))] pub fn lake_toolchain_ver_nightly_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    1 => (0, 1), 2 => (0), _ => (0)
}
/// `Lake.instDecidableEqSemVerCore`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.instDecidableEqSemVerCore",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj")
)]
pub fn lake_inst_decidable_eq_sem_ver_core<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1, x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: u8 = call_l_lake_instdecidableeqsemvercore_deceq(x_1, x_2);
    (x_3) != 0
}
/// `Lake.instDecidableEqStdVer`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.instDecidableEqStdVer",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj")
)]
pub fn lake_inst_decidable_eq_std_ver<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1, x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: u8 = call_l_lake_instdecidableeqstdver_deceq(x_1, x_2);
    (x_3) != 0
}
/// `Lake.instDecidableEqToolchainVer`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.instDecidableEqToolchainVer",
    boxed,
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj")
)]
pub fn lake_inst_decidable_eq_toolchain_ver<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: A1, x_2: A2) -> bool {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: u8 = call_l_lake_instdecidableeqtoolchainver_deceq(x_1.clone(), x_2.clone());
    (x_3) != 0
}
/// `Lake.instDecidableEqToolchainVer.decEq`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.instDecidableEqToolchainVer.decEq",
    boxed,
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj")
)]
pub fn lake_inst_decidable_eq_toolchain_ver_dec_eq<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: A1, x_2: A2) -> bool {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    (match x_1.unbox().unwrap_or_else(|| usize::from(x_1.tag().expect(
        "an object"))) { 0 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 0 => { let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
        let x_4: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone();
        let x_5: u8 = call_l_lake_instdecidableeqstdver_deceq(&x_3, &x_4); x_5 } _ => { let x_6: u8 = 0u8;
        x_6 } } } 1 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 1 => { let x_7: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
        let x_8: lean_obj::Obj = x_1.ctor().expect("a constructor").field(2).clone();
        let x_9: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone();
        let x_10: lean_obj::Obj = x_2.ctor().expect("a constructor").field(2).clone();
        let x_11: u8 = call_l_lake_instdecidableeqdate_deceq(&x_7, &x_9);
        match x_11 as usize { 0 => {  x_11 } 1 => { let x_12: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_instdecidableeqnat_boxed_0()); let x_13: u8 = { let (i1_1, i1_2, i1_3,): (lean_obj::Obj, lean_obj::Obj,
        lean_obj::Obj,) = (x_12.clone(), x_8.clone(), x_10.clone(),);  match i1_2.unbox().unwrap_or_else(|| usize::from(
        i1_2.tag().expect("an object"))) { 0 => {  match i1_3.unbox().unwrap_or_else(|| usize::from(i1_3.tag().expect(
        "an object"))) { 0 => { let i1_4: u8 = 1u8; i1_4 } 1 => { let i1_5: u8 = 0u8; i1_5 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  match i1_3.unbox().unwrap_or_else(|| usize::from(i1_3.tag().expect(
        "an object"))) { 0 => { let i1_6: u8 = 0u8; i1_6 } 1 => { let i1_7: lean_obj::Obj = i1_2.ctor().expect(
        "a constructor").field(0).clone(); let i1_8: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(0).clone();
        let i1_9: lean_obj::Obj = <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&i1_1.clone()).apply(
        vec![i1_7.clone(), i1_8.clone()]); let i1_10: u8 = <lean_types::Boxed<u8> as lean_types::BoxedApi<u8>>::get(
        <lean_types::Boxed<u8> as lean_obj::Value>::cast_ref(&i1_9.clone())); i1_10 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
        x_13 } _ => unreachable!("a constructor the case lists") } } _ => { let x_14: u8 = 0u8;
        x_14 } } } 2 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 2 => { let x_15: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
        let x_16: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone(); let x_17: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_15)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_16)));
        x_17 } _ => { let x_18: u8 = 0u8; x_18 } } } 3 => {  match x_2.unbox().unwrap_or_else(|| usize::from(
        x_2.tag().expect("an object"))) { 3 => { let x_19: lean_obj::Obj = x_1.ctor().expect("a constructor").field(
        1).clone(); let x_20: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone();
        let x_21: u8 = u8::from(<lean_obj::LString as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_19)).as_str() == <lean_obj::LString as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_20)).as_str()); x_21 } _ => { let x_22: u8 = 0u8;
        x_22 } } } _ => unreachable!("a constructor the case lists") }) != 0
}
/// `Lake.instReprStdVer.repr._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lake.instReprStdVer.repr._redArg", types(x0 = "lean_obj::Obj"))]
pub fn lake_inst_repr_std_ver_repr_red_arg<A1: lean_obj::Value>(x_1: A1) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
    let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
    let jp_1 = |mut x_4: lean_obj::Obj,
        x_5: u8| { let x_6: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__5.get().clone();
        let x_7: lean_obj::Obj = K_L_LAKE_INSTREPRSTDVER_REPR___REDARG___CLOSED__3.get().clone();
        let x_8: lean_obj::Obj = K_L_LAKE_INSTREPRSTDVER_REPR___REDARG___CLOSED__4.get().clone();
        let x_9: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_2.clone(),);
        let i1_2: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(0).clone();
        let i1_3: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(1).clone();
        let i1_4: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(2).clone();
        let i1_5: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__5.get().clone();
        let i1_6: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__6.get().clone();
        let i1_7: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__7.get().clone();
        let i1_8: lean_obj::Obj = call_l_nat_reprfast(i1_2.clone()); let i1_9: lean_obj::Obj = lean_obj::Obj::new_ctor(3,
        [i1_8.clone()], 0).finish(); let i1_10: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_7.clone(), i1_9.clone()],
        0).finish(); let i1_11: u8 = 0u8; let mut i1_12: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_10.clone()],
        1).finish(); i1_12.make_mut().expect("a new constructor").set_u8(0, i1_11);
        let i1_13: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_6.clone(), i1_12.clone()], 0).finish();
        let i1_14: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__9.get().clone();
        let i1_15: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_13.clone(), i1_14.clone()], 0).finish();
        let i1_16: lean_obj::Obj = lean_obj::Obj::boxed(1); let i1_17: lean_obj::Obj = lean_obj::Obj::new_ctor(5,
        [i1_15.clone(), i1_16.clone()], 0).finish();
        let i1_18: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__11.get().clone();
        let i1_19: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_17.clone(), i1_18.clone()], 0).finish();
        let i1_20: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_19.clone(), i1_5.clone()], 0).finish();
        let i1_21: lean_obj::Obj = call_l_nat_reprfast(i1_3.clone()); let i1_22: lean_obj::Obj = lean_obj::Obj::new_ctor(
        3, [i1_21.clone()], 0).finish(); let i1_23: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_7.clone(),
        i1_22.clone()], 0).finish(); let mut i1_24: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_23.clone()],
        1).finish(); i1_24.make_mut().expect("a new constructor").set_u8(0, i1_11);
        let i1_25: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_20.clone(), i1_24.clone()], 0).finish();
        let i1_26: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_25.clone(), i1_14.clone()], 0).finish();
        let i1_27: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_26.clone(), i1_16.clone()], 0).finish();
        let i1_28: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__13.get().clone();
        let i1_29: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_27.clone(), i1_28.clone()], 0).finish();
        let i1_30: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_29.clone(), i1_5.clone()], 0).finish();
        let i1_31: lean_obj::Obj = call_l_nat_reprfast(i1_4.clone()); let i1_32: lean_obj::Obj = lean_obj::Obj::new_ctor(
        3, [i1_31.clone()], 0).finish(); let i1_33: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_7.clone(),
        i1_32.clone()], 0).finish(); let mut i1_34: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_33.clone()],
        1).finish(); i1_34.make_mut().expect("a new constructor").set_u8(0, i1_11);
        let i1_35: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_30.clone(), i1_34.clone()], 0).finish();
        let i1_36: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__16.get().clone();
        let i1_37: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__17.get().clone();
        let i1_38: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_37.clone(), i1_35.clone()], 0).finish();
        let i1_39: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__18.get().clone();
        let i1_40: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_38.clone(), i1_39.clone()], 0).finish();
        let i1_41: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_36.clone(), i1_40.clone()], 0).finish();
        let mut i1_42: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_41.clone()], 1).finish(); i1_42.make_mut().expect(
        "a new constructor").set_u8(0, i1_11); i1_42 }; let jp_2 = |x_10: lean_obj::Obj| { let x_11: u8 = 0u8;
        let mut x_12: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_10.clone()], 1).finish(); x_12.make_mut().expect(
        "a new constructor").set_u8(0, x_11); let x_13: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_7.clone(),
        x_12.clone()], 0).finish();
        let x_14: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__9.get().clone();
        let x_15: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_13.clone(), x_14.clone()], 0).finish();
        let x_16: lean_obj::Obj = lean_obj::Obj::boxed(1); let x_17: lean_obj::Obj = lean_obj::Obj::new_ctor(5,
        [x_15.clone(), x_16.clone()], 0).finish();
        let x_18: lean_obj::Obj = K_L_LAKE_INSTREPRSTDVER_REPR___REDARG___CLOSED__6.get().clone();
        let x_19: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_17.clone(), x_18.clone()], 0).finish();
        let x_20: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_19.clone(), x_6.clone()], 0).finish();
        let x_21: lean_obj::Obj = call_l_string_quote(x_3.clone()); let x_22: lean_obj::Obj = lean_obj::Obj::new_ctor(3,
        [x_21.clone()], 0).finish(); let x_23: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_8.clone(), x_22.clone()],
        0).finish(); let mut x_24: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_23.clone()], 1).finish();
        x_24.make_mut().expect("a new constructor").set_u8(0, x_11); let x_25: lean_obj::Obj = lean_obj::Obj::new_ctor(5,
        [x_20.clone(), x_24.clone()], 0).finish();
        let x_26: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__16.get().clone();
        let x_27: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__17.get().clone();
        let x_28: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_27.clone(), x_25.clone()], 0).finish();
        let x_29: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__18.get().clone();
        let x_30: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_28.clone(), x_29.clone()], 0).finish();
        let x_31: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_26.clone(), x_30.clone()], 0).finish();
        let mut x_32: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_31.clone()], 1).finish(); x_32.make_mut().expect(
        "a new constructor").set_u8(0, x_11); x_32 }; match x_5 as usize { 0 => { x_4.make_mut().expect(
        "a constructor").set_tag(4, 2, 0); x_4.make_mut().expect("a constructor").set(1, x_9.clone());
        x_4.make_mut().expect("a constructor").set(0, x_8.clone()); jp_2(
        x_4.clone()) } 1 => { let x_33: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_8.clone(), x_9.clone()],
        0).finish(); jp_2(x_33.clone()) } _ => unreachable!("a constructor the case lists") } };
    let x_34: u8 = u8::from(!x_1.is_exclusive());
    match x_34 as usize { 0 => {  jp_1(x_1.clone(), x_34) } 1 => {  jp_1(lean_obj::Obj::boxed(0),
        x_34) } _ => unreachable!("a constructor the case lists") }
}
/// `Lake.instReprToolchainVer`, from its IR.
#[lean_obj::lean_export("Lake.instReprToolchainVer", module = "Lake.Util.Version")]
pub fn lake_inst_repr_toolchain_ver() -> lean_obj::Obj {
    K_L_LAKE_INSTREPRTOOLCHAINVER.get().clone()
}
/// `Lake.instReprToolchainVer.repr`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.instReprToolchainVer.repr",
    boxed,
    types(x0 = "lean_obj::Obj", x1 = "&lean_obj::Nat")
)]
pub fn lake_inst_repr_toolchain_ver_repr<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: A1, x_2: &A2) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    match x_1.unbox().unwrap_or_else(|| usize::from(x_1.tag().expect(
        "an object"))) { 0 => { let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |x_4: lean_obj::Obj,
        x_5: u8| { let jp_2 = |x_6: lean_obj::Obj| { let x_7: lean_obj::Obj = K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__2.get().clone();
        let x_8: lean_obj::Obj = call_l_lake_instreprstdver_repr_redarg(x_3.clone());
        let jp_3 = |x_9: lean_obj::Obj| { let x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_6.clone(), x_9.clone()],
        0).finish(); let x_11: u8 = 0u8; let mut x_12: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_10.clone()],
        1).finish(); x_12.make_mut().expect("a new constructor").set_u8(0, x_11);
        let x_13: lean_obj::Obj = call_l_repr_addappparen(x_12.clone(), x_2); x_13 };
        match x_5 as usize { 0 => { let mut x_4 = x_4.clone(); x_4.make_mut().expect("a constructor").set_tag(5, 2, 0);
        x_4.make_mut().expect("a constructor").set(1, x_8.clone()); x_4.make_mut().expect("a constructor").set(0,
        x_7.clone()); jp_3(x_4.clone()) } 1 => { let x_14: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_7.clone(),
        x_8.clone()], 0).finish(); jp_3(x_14.clone()) } _ => unreachable!("a constructor the case lists") } };
        let x_15: lean_obj::Obj = lean_obj::Obj::boxed(1024); let x_16: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_15)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
        match x_16 as usize { 0 => { let x_17: lean_obj::Obj = K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__3.get().clone();
        jp_2(
        x_17.clone()) } 1 => { let x_18: lean_obj::Obj = K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__4.get().clone();
        jp_2(x_18.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_19: u8 = u8::from(
        !x_1.is_exclusive()); match x_19 as usize { 0 => { let _x_20: lean_obj::Obj = x_1.ctor().expect(
        "a constructor").field(0).clone(); jp_1(x_1.clone(), x_19) } 1 => {  jp_1(lean_obj::Obj::boxed(0),
        x_19) } _ => unreachable!("a constructor the case lists") } } 1 => { let x_21: lean_obj::Obj = x_1.ctor().expect(
        "a constructor").field(1).clone(); let x_22: lean_obj::Obj = x_1.ctor().expect("a constructor").field(2).clone();
        let jp_4 = |x_23: lean_obj::Obj| { let x_24: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let x_25: lean_obj::Obj = K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__7.get().clone();
        let x_26: lean_obj::Obj = lean_obj::Obj::boxed(1024); let x_27: lean_obj::Obj = { let (i1_1,): (
        lean_obj::Obj,) = (x_21.clone(),); let i1_2: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(0).clone();
        let i1_3: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(1).clone();
        let i1_4: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(2).clone();
        let i1_5: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__5.get().clone();
        let i1_6: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__6.get().clone();
        let i1_7: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__7.get().clone();
        let i1_8: lean_obj::Obj = call_l_nat_reprfast(i1_2.clone()); let i1_9: lean_obj::Obj = lean_obj::Obj::new_ctor(3,
        [i1_8.clone()], 0).finish(); let i1_10: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_7.clone(), i1_9.clone()],
        0).finish(); let i1_11: u8 = 0u8; let mut i1_12: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_10.clone()],
        1).finish(); i1_12.make_mut().expect("a new constructor").set_u8(0, i1_11);
        let i1_13: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_6.clone(), i1_12.clone()], 0).finish();
        let i1_14: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__9.get().clone();
        let i1_15: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_13.clone(), i1_14.clone()], 0).finish();
        let i1_16: lean_obj::Obj = lean_obj::Obj::boxed(1); let i1_17: lean_obj::Obj = lean_obj::Obj::new_ctor(5,
        [i1_15.clone(), i1_16.clone()], 0).finish();
        let i1_18: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__11.get().clone();
        let i1_19: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_17.clone(), i1_18.clone()], 0).finish();
        let i1_20: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_19.clone(), i1_5.clone()], 0).finish();
        let i1_21: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__12.get().clone();
        let i1_22: lean_obj::Obj = call_l_nat_reprfast(i1_3.clone()); let i1_23: lean_obj::Obj = lean_obj::Obj::new_ctor(
        3, [i1_22.clone()], 0).finish(); let i1_24: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_21.clone(),
        i1_23.clone()], 0).finish(); let mut i1_25: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_24.clone()],
        1).finish(); i1_25.make_mut().expect("a new constructor").set_u8(0, i1_11);
        let i1_26: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_20.clone(), i1_25.clone()], 0).finish();
        let i1_27: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_26.clone(), i1_14.clone()], 0).finish();
        let i1_28: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_27.clone(), i1_16.clone()], 0).finish();
        let i1_29: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__14.get().clone();
        let i1_30: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_28.clone(), i1_29.clone()], 0).finish();
        let i1_31: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_30.clone(), i1_5.clone()], 0).finish();
        let i1_32: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__15.get().clone();
        let i1_33: lean_obj::Obj = call_l_nat_reprfast(i1_4.clone()); let i1_34: lean_obj::Obj = lean_obj::Obj::new_ctor(
        3, [i1_33.clone()], 0).finish(); let i1_35: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_32.clone(),
        i1_34.clone()], 0).finish(); let mut i1_36: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_35.clone()],
        1).finish(); i1_36.make_mut().expect("a new constructor").set_u8(0, i1_11);
        let i1_37: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_31.clone(), i1_36.clone()], 0).finish();
        let i1_38: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__18.get().clone();
        let i1_39: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__19.get().clone();
        let i1_40: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_39.clone(), i1_37.clone()], 0).finish();
        let i1_41: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__20.get().clone();
        let i1_42: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_40.clone(), i1_41.clone()], 0).finish();
        let i1_43: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_38.clone(), i1_42.clone()], 0).finish();
        let mut i1_44: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_43.clone()], 1).finish(); i1_44.make_mut().expect(
        "a new constructor").set_u8(0, i1_11); i1_44 }; let x_28: lean_obj::Obj = lean_obj::Obj::new_ctor(5,
        [x_25.clone(), x_27.clone()], 0).finish(); let x_29: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_28.clone(),
        x_24.clone()], 0).finish(); let x_30: lean_obj::Obj = { let (i1_1, i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (
        x_22.clone(), x_26.clone(),);  match i1_1.unbox().unwrap_or_else(|| usize::from(i1_1.tag().expect(
        "an object"))) { 0 => { let i1_3: lean_obj::Obj = K_L_OPTION_REPR___AT___00LAKE_INSTREPRTOOLCHAINVER_REPR_SPEC__0___CLOSED__1.get().clone();
        i1_3 } 1 => { let i1_4: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(0).clone();
        let jp_1 = |mut i1_5: lean_obj::Obj,
        i1_6: u8| { let i1_7: lean_obj::Obj = K_L_OPTION_REPR___AT___00LAKE_INSTREPRTOOLCHAINVER_REPR_SPEC__0___CLOSED__3.get().clone();
        let i1_8: lean_obj::Obj = call_l_nat_reprfast(i1_4.clone());
        let jp_2 = |i1_9: lean_obj::Obj| { let i1_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_7.clone(),
        i1_9.clone()], 0).finish(); let i1_11: lean_obj::Obj = call_l_repr_addappparen(i1_10.clone(), &i1_2); i1_11 };
        match i1_6 as usize { 0 => { i1_5.make_mut().expect("a constructor").set_tag(3, 1, 0); i1_5.make_mut().expect(
        "a constructor").set(0, i1_8.clone()); jp_2(
        i1_5.clone()) } 1 => { let i1_12: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [i1_8.clone()], 0).finish(); jp_2(
        i1_12.clone()) } _ => unreachable!("a constructor the case lists") } }; let i1_13: u8 = u8::from(
        !i1_1.is_exclusive()); match i1_13 as usize { 0 => {  jp_1(i1_1.clone(), i1_13) } 1 => {  jp_1(
        lean_obj::Obj::boxed(0), i1_13) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } }; let x_31: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_29.clone(),
        x_30.clone()], 0).finish(); let x_32: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_23.clone(), x_31.clone()],
        0).finish(); let x_33: u8 = 0u8; let mut x_34: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_32.clone()],
        1).finish(); x_34.make_mut().expect("a new constructor").set_u8(0, x_33);
        let x_35: lean_obj::Obj = call_l_repr_addappparen(x_34.clone(), x_2); x_35 };
        let x_36: lean_obj::Obj = lean_obj::Obj::boxed(1024); let x_37: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_36)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
        match x_37 as usize { 0 => { let x_38: lean_obj::Obj = K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__3.get().clone();
        jp_4(
        x_38.clone()) } 1 => { let x_39: lean_obj::Obj = K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__4.get().clone();
        jp_4(x_39.clone()) } _ => unreachable!(
        "a constructor the case lists") } } 2 => { let x_40: lean_obj::Obj = x_1.ctor().expect("a constructor").field(
        1).clone(); let jp_5 = |x_41: lean_obj::Obj,
        x_42: u8| { let jp_6 = |x_43: lean_obj::Obj| { let x_44: lean_obj::Obj = K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__10.get().clone();
        let x_45: lean_obj::Obj = call_l_nat_reprfast(x_40.clone()); let x_46: lean_obj::Obj = lean_obj::Obj::new_ctor(3,
        [x_45.clone()], 0).finish(); let jp_7 = |x_47: lean_obj::Obj| { let x_48: lean_obj::Obj = lean_obj::Obj::new_ctor(
        4, [x_43.clone(), x_47.clone()], 0).finish(); let x_49: u8 = 0u8;
        let mut x_50: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_48.clone()], 1).finish(); x_50.make_mut().expect(
        "a new constructor").set_u8(0, x_49); let x_51: lean_obj::Obj = call_l_repr_addappparen(x_50.clone(), x_2);
        x_51 }; match x_42 as usize { 0 => { let mut x_41 = x_41.clone(); x_41.make_mut().expect("a constructor").set_tag(
        5, 2, 0); x_41.make_mut().expect("a constructor").set(1, x_46.clone()); x_41.make_mut().expect(
        "a constructor").set(0, x_44.clone()); jp_7(
        x_41.clone()) } 1 => { let x_52: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_44.clone(), x_46.clone()],
        0).finish(); jp_7(x_52.clone()) } _ => unreachable!("a constructor the case lists") } };
        let x_53: lean_obj::Obj = lean_obj::Obj::boxed(1024); let x_54: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_53)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
        match x_54 as usize { 0 => { let x_55: lean_obj::Obj = K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__3.get().clone();
        jp_6(
        x_55.clone()) } 1 => { let x_56: lean_obj::Obj = K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__4.get().clone();
        jp_6(x_56.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_57: u8 = u8::from(
        !x_1.is_exclusive()); match x_57 as usize { 0 => { let _x_58: lean_obj::Obj = x_1.ctor().expect(
        "a constructor").field(0).clone(); jp_5(x_1.clone(), x_57) } 1 => {  jp_5(lean_obj::Obj::boxed(0),
        x_57) } _ => unreachable!("a constructor the case lists") } } 3 => { let x_59: lean_obj::Obj = x_1.ctor().expect(
        "a constructor").field(1).clone(); let jp_8 = |x_60: lean_obj::Obj,
        x_61: u8| { let jp_9 = |x_62: lean_obj::Obj| { let x_63: lean_obj::Obj = K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__13.get().clone();
        let x_64: lean_obj::Obj = call_l_string_quote(x_59.clone()); let x_65: lean_obj::Obj = lean_obj::Obj::new_ctor(3,
        [x_64.clone()], 0).finish();
        let jp_10 = |x_66: lean_obj::Obj| { let x_67: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_62.clone(),
        x_66.clone()], 0).finish(); let x_68: u8 = 0u8; let mut x_69: lean_obj::Obj = lean_obj::Obj::new_ctor(6,
        [x_67.clone()], 1).finish(); x_69.make_mut().expect("a new constructor").set_u8(0, x_68);
        let x_70: lean_obj::Obj = call_l_repr_addappparen(x_69.clone(), x_2); x_70 };
        match x_61 as usize { 0 => { let mut x_60 = x_60.clone(); x_60.make_mut().expect("a constructor").set_tag(5, 2,
        0); x_60.make_mut().expect("a constructor").set(1, x_65.clone()); x_60.make_mut().expect("a constructor").set(0,
        x_63.clone()); jp_10(x_60.clone()) } 1 => { let x_71: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_63.clone(),
        x_65.clone()], 0).finish(); jp_10(x_71.clone()) } _ => unreachable!("a constructor the case lists") } };
        let x_72: lean_obj::Obj = lean_obj::Obj::boxed(1024); let x_73: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_72)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
        match x_73 as usize { 0 => { let x_74: lean_obj::Obj = K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__3.get().clone();
        jp_9(
        x_74.clone()) } 1 => { let x_75: lean_obj::Obj = K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__4.get().clone();
        jp_9(x_75.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_76: u8 = u8::from(
        !x_1.is_exclusive()); match x_76 as usize { 0 => { let _x_77: lean_obj::Obj = x_1.ctor().expect(
        "a constructor").field(0).clone(); jp_8(x_1.clone(), x_76) } 1 => {  jp_8(lean_obj::Obj::boxed(0),
        x_76) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!("a constructor the case lists") }
}
}
lean_obj::import! {
    fn call_l_lake_instdecidableeqdate_deceq(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj) -> u8 = "l_Lake_instDecidableEqDate_decEq";
    fn call_l_lake_instdecidableeqsemvercore_deceq(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj) -> u8 = "l_Lake_instDecidableEqSemVerCore_decEq";
    fn call_l_lake_instdecidableeqstdver_deceq(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj) -> u8 = "l_Lake_instDecidableEqStdVer_decEq";
    fn call_l_lake_instdecidableeqtoolchainver_deceq(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> u8 = "l_Lake_instDecidableEqToolchainVer_decEq";
    fn call_l_lake_instreprstdver_repr_redarg(
        a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_instReprStdVer_repr___redArg";
    fn call_l_nat_reprfast(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Nat_reprFast";
    fn call_l_repr_addappparen(a0: lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Repr_addAppParen";
    fn call_l_string_quote(a0: lean_obj::Obj) -> lean_obj::Obj = "l_String_quote";
    pap fn pap_l_instdecidableeqnat_boxed_0() -> lean_obj::closure::Closure = "l_instDecidableEqNat___boxed" / 2;
    pap fn pap_l_lake_instreprtoolchainver_repr_boxed_0() -> lean_obj::closure::Closure = "l_Lake_instReprToolchainVer_repr___boxed" / 2;
}
lean_types::lean_items! {
/// `Lake.instReprDate.repr._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("{ "));
    x_1
});
/// `Lake.instReprDate.repr._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("year"));
    x_1
});
/// `Lake.instReprDate.repr._redArg._closed_10`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__10: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("month"));
    x_1
});
/// `Lake.instReprDate.repr._redArg._closed_11`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__11: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__10.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprDate.repr._redArg._closed_12`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__12: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(9);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lake.instReprDate.repr._redArg._closed_13`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__13: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("day"));
    x_1
});
/// `Lake.instReprDate.repr._redArg._closed_14`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__14: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__13.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprDate.repr._redArg._closed_15`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__15: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(7);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lake.instReprDate.repr._redArg._closed_16`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__16: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(" }"));
    x_1
});
/// `Lake.instReprDate.repr._redArg._closed_17`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__17: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).as_str().chars().count() as u64));
    x_2
});
/// `Lake.instReprDate.repr._redArg._closed_18`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__18: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__17.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lake.instReprDate.repr._redArg._closed_19`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__19: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprDate.repr._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprDate.repr._redArg._closed_20`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__20: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__16.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprDate.repr._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lake.instReprDate.repr._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(" := "));
    x_1
});
/// `Lake.instReprDate.repr._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__4.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprDate.repr._redArg._closed_6`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__3.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lake.instReprDate.repr._redArg._closed_7`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(8);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lake.instReprDate.repr._redArg._closed_8`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(","));
    x_1
});
/// `Lake.instReprDate.repr._redArg._closed_9`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__9: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDATE_REPR___REDARG___CLOSED__8.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprSemVerCore.repr._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("{ "));
    x_1
});
/// `Lake.instReprSemVerCore.repr._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("major"));
    x_1
});
/// `Lake.instReprSemVerCore.repr._redArg._closed_10`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__10: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("minor"));
    x_1
});
/// `Lake.instReprSemVerCore.repr._redArg._closed_11`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__11: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__10.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprSemVerCore.repr._redArg._closed_12`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__12: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("patch"));
    x_1
});
/// `Lake.instReprSemVerCore.repr._redArg._closed_13`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__13: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__12.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprSemVerCore.repr._redArg._closed_14`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__14: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(" }"));
    x_1
});
/// `Lake.instReprSemVerCore.repr._redArg._closed_15`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__15: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).as_str().chars().count() as u64));
    x_2
});
/// `Lake.instReprSemVerCore.repr._redArg._closed_16`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__16: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__15.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lake.instReprSemVerCore.repr._redArg._closed_17`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__17: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprSemVerCore.repr._redArg._closed_18`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__18: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__14.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprSemVerCore.repr._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprSemVerCore.repr._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lake.instReprSemVerCore.repr._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(" := "));
    x_1
});
/// `Lake.instReprSemVerCore.repr._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__4.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprSemVerCore.repr._redArg._closed_6`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__3.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lake.instReprSemVerCore.repr._redArg._closed_7`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(9);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lake.instReprSemVerCore.repr._redArg._closed_8`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(","));
    x_1
});
/// `Lake.instReprSemVerCore.repr._redArg._closed_9`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__9: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__8.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprStdVer.repr._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSTDVER_REPR___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("toSemVerCore"));
    x_1
});
/// `Lake.instReprStdVer.repr._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSTDVER_REPR___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRSTDVER_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprStdVer.repr._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSTDVER_REPR___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRSTDVER_REPR___REDARG___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lake.instReprStdVer.repr._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSTDVER_REPR___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRSEMVERCORE_REPR___REDARG___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = K_L_LAKE_INSTREPRSTDVER_REPR___REDARG___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lake.instReprStdVer.repr._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSTDVER_REPR___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(16);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lake.instReprStdVer.repr._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSTDVER_REPR___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("specialDescr"));
    x_1
});
/// `Lake.instReprStdVer.repr._redArg._closed_6`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRSTDVER_REPR___REDARG___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRSTDVER_REPR___REDARG___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprToolchainVer`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRTOOLCHAINVER: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRTOOLCHAINVER___CLOSED__0.get().clone();
    x_1
});
/// `Lake.instReprToolchainVer.repr._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("Lake.ToolchainVer.release"));
    x_1
});
/// `Lake.instReprToolchainVer.repr._closed_1`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprToolchainVer.repr._closed_10`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__10: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__9.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lake.instReprToolchainVer.repr._closed_11`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__11: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("Lake.ToolchainVer.other"));
    x_1
});
/// `Lake.instReprToolchainVer.repr._closed_12`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__12: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__11.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprToolchainVer.repr._closed_13`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__13: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__12.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lake.instReprToolchainVer.repr._closed_2`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__1.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lake.instReprToolchainVer.repr._closed_3`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(2);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lake.instReprToolchainVer.repr._closed_4`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lake.instReprToolchainVer.repr._closed_5`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("Lake.ToolchainVer.nightly"));
    x_1
});
/// `Lake.instReprToolchainVer.repr._closed_6`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprToolchainVer.repr._closed_7`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__6.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lake.instReprToolchainVer.repr._closed_8`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("Lake.ToolchainVer.pr"));
    x_1
});
/// `Lake.instReprToolchainVer.repr._closed_9`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__9: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRTOOLCHAINVER_REPR___CLOSED__8.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprToolchainVer._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRTOOLCHAINVER___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lake_instreprtoolchainver_repr_boxed_0());
    x_1
});
/// `Option.repr._at_.Lake.instReprToolchainVer.repr.spec_0._closed_0`, a closed term the lambdas read, built once.
static K_L_OPTION_REPR___AT___00LAKE_INSTREPRTOOLCHAINVER_REPR_SPEC__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("none"));
    x_1
});
/// `Option.repr._at_.Lake.instReprToolchainVer.repr.spec_0._closed_1`, a closed term the lambdas read, built once.
static K_L_OPTION_REPR___AT___00LAKE_INSTREPRTOOLCHAINVER_REPR_SPEC__0___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_OPTION_REPR___AT___00LAKE_INSTREPRTOOLCHAINVER_REPR_SPEC__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Option.repr._at_.Lake.instReprToolchainVer.repr.spec_0._closed_2`, a closed term the lambdas read, built once.
static K_L_OPTION_REPR___AT___00LAKE_INSTREPRTOOLCHAINVER_REPR_SPEC__0___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("some "));
    x_1
});
/// `Option.repr._at_.Lake.instReprToolchainVer.repr.spec_0._closed_3`, a closed term the lambdas read, built once.
static K_L_OPTION_REPR___AT___00LAKE_INSTREPRTOOLCHAINVER_REPR_SPEC__0___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_OPTION_REPR___AT___00LAKE_INSTREPRTOOLCHAINVER_REPR_SPEC__0___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
}

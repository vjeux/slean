//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instDecidableEqLiteral`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instDecidableEqLiteral",
    boxed,
    types(x0 = "&lean_types::lean::meta::tactic::simp::builtin_simprocs::bit_vec::Literal", x1 = "&lean_types::lean::meta::tactic::simp::builtin_simprocs::bit_vec::Literal")
)]
pub fn _private_lean_meta_tactic_simp_builtin_simprocs_bit_vec_0_bit_vec_inst_decidable_eq_literal<A1: lean_obj::Value,
        A2: lean_obj::Value>(x_1: &A1, x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: u8 = call_l_private_lean_meta_tactic_simp_builtinsimprocs_bitvec_0_bitvec_instdecidableeqliteral_deceq(x_1,
        x_2);
    (x_3) != 0
}
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instDecidableEqLiteral.decEq`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instDecidableEqLiteral.decEq",
    boxed,
    types(x0 = "&lean_types::lean::meta::tactic::simp::builtin_simprocs::bit_vec::Literal", x1 = "&lean_types::lean::meta::tactic::simp::builtin_simprocs::bit_vec::Literal")
)]
pub fn _private_lean_meta_tactic_simp_builtin_simprocs_bit_vec_0_bit_vec_inst_decidable_eq_literal_dec_eq<A1: lean_obj::Value,
        A2: lean_obj::Value>(x_1: &A1, x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
    let x_4: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
    let x_5: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
    let x_6: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone();
    let x_7: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_3)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_5)));
    (match x_7 as usize { 0 => {  x_7 } 1 => { let x_8: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6))); x_8 } _ => unreachable!(
        "a constructor the case lists") }) != 0
}
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral`, from its IR.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral",
    module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec"
)]
pub fn _private_lean_meta_tactic_simp_builtin_simprocs_bit_vec_0_bit_vec_inst_repr_literal() -> lean_obj::Obj {
    K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL.get().clone()
}
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral.repr`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral.repr",
    boxed,
    red_arg(x0),
    types(x0 = "lean_types::lean::meta::tactic::simp::builtin_simprocs::bit_vec::Literal", x1 = "&lean_obj::Nat")
)]
pub fn _private_lean_meta_tactic_simp_builtin_simprocs_bit_vec_0_bit_vec_inst_repr_literal_repr<A1: lean_obj::Value,
        A2: lean_obj::Value>(x_1: A1, _x_2: &A2) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_3: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_1.clone(),);
        let i1_2: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(0).clone();
        let i1_3: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut i1_4: lean_obj::Obj,
        i1_5: u8| { let i1_6: lean_obj::Obj = K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__5.get().clone();
        let i1_7: lean_obj::Obj = K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__6.get().clone();
        let i1_8: lean_obj::Obj = K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__7.get().clone();
        let i1_9: lean_obj::Obj = call_l_nat_reprfast(i1_2.clone()); let i1_10: lean_obj::Obj = lean_obj::Obj::new_ctor(3,
        [i1_9.clone()], 0).finish(); let jp_2 = |i1_11: lean_obj::Obj| { let i1_12: u8 = 0u8;
        let mut i1_13: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_11.clone()], 1).finish(); i1_13.make_mut().expect(
        "a new constructor").set_u8(0, i1_12); let i1_14: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_7.clone(),
        i1_13.clone()], 0).finish();
        let i1_15: lean_obj::Obj = K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__9.get().clone();
        let i1_16: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_14.clone(), i1_15.clone()], 0).finish();
        let i1_17: lean_obj::Obj = lean_obj::Obj::boxed(1); let i1_18: lean_obj::Obj = lean_obj::Obj::new_ctor(5,
        [i1_16.clone(), i1_17.clone()], 0).finish();
        let i1_19: lean_obj::Obj = K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__11.get().clone();
        let i1_20: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_18.clone(), i1_19.clone()], 0).finish();
        let i1_21: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_20.clone(), i1_6.clone()], 0).finish();
        let i1_22: lean_obj::Obj = K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__12.get().clone();
        let i1_23: lean_obj::Obj = call_l_bitvec_repr(i1_2.clone(), i1_3.clone());
        let i1_24: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_22.clone(), i1_23.clone()], 0).finish();
        let mut i1_25: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_24.clone()], 1).finish(); i1_25.make_mut().expect(
        "a new constructor").set_u8(0, i1_12); let i1_26: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_21.clone(),
        i1_25.clone()], 0).finish();
        let i1_27: lean_obj::Obj = K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__15.get().clone();
        let i1_28: lean_obj::Obj = K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__16.get().clone();
        let i1_29: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_28.clone(), i1_26.clone()], 0).finish();
        let i1_30: lean_obj::Obj = K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__17.get().clone();
        let i1_31: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_29.clone(), i1_30.clone()], 0).finish();
        let i1_32: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_27.clone(), i1_31.clone()], 0).finish();
        let mut i1_33: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_32.clone()], 1).finish(); i1_33.make_mut().expect(
        "a new constructor").set_u8(0, i1_12); i1_33 }; match i1_5 as usize { 0 => { i1_4.make_mut().expect(
        "a constructor").set_tag(4, 2, 0); i1_4.make_mut().expect("a constructor").set(1, i1_10.clone());
        i1_4.make_mut().expect("a constructor").set(0, i1_8.clone()); jp_2(
        i1_4.clone()) } 1 => { let i1_34: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_8.clone(), i1_10.clone()],
        0).finish(); jp_2(i1_34.clone()) } _ => unreachable!("a constructor the case lists") } };
        let i1_35: u8 = u8::from(!i1_1.is_exclusive()); match i1_35 as usize { 0 => {  jp_1(i1_1.clone(),
        i1_35) } 1 => {  jp_1(lean_obj::Obj::boxed(0), i1_35) } _ => unreachable!("a constructor the case lists") } };
    x_3
}
}
lean_obj::import! {
    fn call_l_bitvec_repr(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_BitVec_repr";
    fn call_l_nat_reprfast(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Nat_reprFast";
    fn call_l_private_lean_meta_tactic_simp_builtinsimprocs_bitvec_0_bitvec_instdecidableeqliteral_deceq(
        a0: &lean_obj::Obj,
        a1: &lean_obj::Obj) -> u8 = "l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_BitVec_0__BitVec_instDecidableEqLiteral_decEq";
    pap fn pap_l_private_lean_meta_tactic_simp_builtinsimprocs_bitvec_0_bitvec_instreprliteral_repr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_BitVec_0__BitVec_instReprLiteral_repr___boxed" / 2;
}
lean_types::lean_items! {
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral`, a closed term the lambdas read, built once.
static K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL___CLOSED__0.get().clone();
    x_1
});
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral.repr._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("{ "));
    x_1
});
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral.repr._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("n"));
    x_1
});
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral.repr._redArg._closed_10`, a closed term the lambdas read, built once.
static K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__10: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("value"));
    x_1
});
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral.repr._redArg._closed_11`, a closed term the lambdas read, built once.
static K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__11: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__10.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral.repr._redArg._closed_12`, a closed term the lambdas read, built once.
static K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__12: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(9);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral.repr._redArg._closed_13`, a closed term the lambdas read, built once.
static K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__13: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(" }"));
    x_1
});
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral.repr._redArg._closed_14`, a closed term the lambdas read, built once.
static K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__14: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).as_str().chars().count() as u64));
    x_2
});
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral.repr._redArg._closed_15`, a closed term the lambdas read, built once.
static K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__15: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__14.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral.repr._redArg._closed_16`, a closed term the lambdas read, built once.
static K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__16: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral.repr._redArg._closed_17`, a closed term the lambdas read, built once.
static K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__17: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__13.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral.repr._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral.repr._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral.repr._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(" := "));
    x_1
});
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral.repr._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__4.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral.repr._redArg._closed_6`, a closed term the lambdas read, built once.
static K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__3.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral.repr._redArg._closed_7`, a closed term the lambdas read, built once.
static K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(5);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral.repr._redArg._closed_8`, a closed term the lambdas read, built once.
static K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(","));
    x_1
});
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral.repr._redArg._closed_9`, a closed term the lambdas read, built once.
static K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__9: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL_REPR___REDARG___CLOSED__8.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.BitVec.0.BitVec.instReprLiteral._closed_0`, a closed term the lambdas read, built once.
static K_L___PRIVATE_LEAN_META_TACTIC_SIMP_BUILTINSIMPROCS_BITVEC_0__BITVEC_INSTREPRLITERAL___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_private_lean_meta_tactic_simp_builtinsimprocs_bitvec_0_bitvec_instreprliteral_repr_boxed_0());
    x_1
});
}

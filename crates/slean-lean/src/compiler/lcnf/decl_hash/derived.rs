//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Compiler.LCNF.instHashableDecl`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instHashableDecl", boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_hashable_decl<A1: lean_types::BoxedScalar>(x_1: A1) -> lean_obj::Obj {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_compiler_lcnf_insthashabledecl_hash_boxed_1(
        x_2.clone()));
    x_3
}
/// `Lean.Compiler.LCNF.instHashableDecl.hash`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instHashableDecl.hash", boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity", x1 = "&lean_types::lean::compiler::lcnf::basic::Decl"))]
pub fn lean_compiler_lcnf_inst_hashable_decl_hash<A1: lean_types::BoxedScalar, A2: lean_obj::Value>(x_1: A1,
        x_2: &A2) -> u64 {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
    let x_4: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone();
    let x_5: u8 = { let c = x_2.ctor().expect("a constructor"); c.u8(8 * (3 - c.num_objs()) + 0) };
    let x_6: lean_obj::Obj = x_2.ctor().expect("a constructor").field(2).clone();
    let x_7: u64 = 0u64;
    let x_8: u64 = call_l_lean_compiler_lcnf_insthashablesignature_hash_redarg(&x_3);
    let x_9: u64 = lean_types::hash_eq::mix_hash(x_7, x_8);
    let x_10: u64 = call_l_lean_compiler_lcnf_insthashabledeclvalue_hash(x_1, &x_4);
    let x_11: u64 = lean_types::hash_eq::mix_hash(x_9, x_10);
    let jp_1 = |x_12: u64| { let x_13: u64 = lean_types::hash_eq::mix_hash(x_11, x_12); match x_6.unbox().unwrap_or_else(
        || usize::from(x_6.tag().expect("an object"))) { 0 => { let x_14: u64 = 11u64;
        let x_15: u64 = lean_types::hash_eq::mix_hash(x_13, x_14);
        x_15 } 1 => { let x_16: lean_obj::Obj = x_6.ctor().expect("a constructor").field(0).clone();
        let x_17: u8 = <lean_types::Boxed<u8> as lean_types::BoxedApi<u8>>::get(
        <lean_types::Boxed<u8> as lean_obj::Value>::cast_ref(&x_16.clone()));
        let x_18: u64 = call_l_lean_compiler_insthashableinlineattributekind_hash(x_17); let x_19: u64 = 13u64;
        let x_20: u64 = lean_types::hash_eq::mix_hash(x_18, x_19); let x_21: u64 = lean_types::hash_eq::mix_hash(x_13,
        x_20); x_21 } _ => unreachable!("a constructor the case lists") } };
    match x_5 as usize { 0 => { let x_22: u64 = 13u64; jp_1(x_22) } 1 => { let x_23: u64 = 11u64; jp_1(
        x_23) } _ => unreachable!("a constructor the case lists") }
}
/// `Lean.Compiler.LCNF.instHashableDeclValue`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instHashableDeclValue", boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_hashable_decl_value<A1: lean_types::BoxedScalar>(x_1: A1) -> lean_obj::Obj {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_compiler_lcnf_insthashabledeclvalue_hash_boxed_1(
        x_2.clone()));
    x_3
}
/// `Lean.Compiler.LCNF.instHashableDeclValue.hash`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instHashableDeclValue.hash", boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity", x1 = "&lean_types::lean::compiler::lcnf::basic::DeclValue"))]
pub fn lean_compiler_lcnf_inst_hashable_decl_value_hash<A1: lean_types::BoxedScalar, A2: lean_obj::Value>(x_1: A1,
        x_2: &A2) -> u64 {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 0 => { let x_3: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let x_4: u64 = 0u64; let x_5: u64 = call_l_lean_compiler_lcnf_hashcode(x_1, &x_3);
        let x_6: u64 = lean_types::hash_eq::mix_hash(x_4, x_5); x_6 } 1 => { let x_7: lean_obj::Obj = x_2.ctor().expect(
        "a constructor").field(0).clone(); let x_8: u64 = 1u64;
        let x_9: u64 = call_l_lean_insthashableexternattrdata_hash(&x_7); let x_10: u64 = lean_types::hash_eq::mix_hash(
        x_8, x_9); x_10 } _ => unreachable!("a constructor the case lists") }
}
/// `Lean.Compiler.LCNF.instHashableSignature`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instHashableSignature", boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_hashable_signature<A1: lean_types::BoxedScalar>(x_1: A1) -> lean_obj::Obj {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_compiler_lcnf_insthashablesignature_hash_boxed_1(
        x_2.clone()));
    x_3
}
/// `Lean.Compiler.LCNF.instHashableSignature.hash`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instHashableSignature.hash", boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity", x1 = "&lean_types::lean::compiler::lcnf::basic::Signature"))]
pub fn lean_compiler_lcnf_inst_hashable_signature_hash<A1, A2: lean_obj::Value>(_x_1: A1, x_2: &A2) -> u64 {
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: u64 = call_l_lean_compiler_lcnf_insthashablesignature_hash_redarg(x_2);
    x_3
}
/// `Lean.Compiler.LCNF.instHashableSignature.hash._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.instHashableSignature.hash._redArg",
    boxed,
    types(x0 = "&lean_obj::Obj")
)]
pub fn lean_compiler_lcnf_inst_hashable_signature_hash_red_arg<A1: lean_obj::Value>(x_1: &A1) -> u64 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
    let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
    let x_4: lean_obj::Obj = x_1.ctor().expect("a constructor").field(2).clone();
    let x_5: lean_obj::Obj = x_1.ctor().expect("a constructor").field(3).clone();
    let x_6: u8 = { let c = x_1.ctor().expect("a constructor"); c.u8(8 * (4 - c.num_objs()) + 0) };
    let jp_1 = |x_7: u64, x_8: u64| { let x_9: u64 = lean_types::hash_eq::mix_hash(x_7, x_8);
        match x_6 as usize { 0 => { let x_10: u64 = 13u64; let x_11: u64 = lean_types::hash_eq::mix_hash(x_9, x_10);
        x_11 } 1 => { let x_12: u64 = 11u64; let x_13: u64 = lean_types::hash_eq::mix_hash(x_9, x_12);
        x_13 } _ => unreachable!("a constructor the case lists") } };
    let x_14: u64 = 0u64;
    let jp_2 = |x_15: u64| { let x_16: u64 = lean_types::hash_eq::mix_hash(x_14, x_15); let x_17: u64 = 7u64;
        let x_18: u64 = { let (i1_1, i1_2,): (u64, lean_obj::Obj,) = (x_17, x_3.clone(),);
         match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => {  i1_1 } 1 => { let i1_3: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(
        0).clone(); let i1_4: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |i1_5: u64| { let i1_6: u64 = lean_types::hash_eq::mix_hash(i1_1, i1_5); let i1_7: u64 = { let (i2_1,
        i2_2,): (u64, lean_obj::Obj,) = (i1_6, i1_4.clone(),);  match i2_2.unbox().unwrap_or_else(|| usize::from(
        i2_2.tag().expect("an object"))) { 0 => {  i2_1 } 1 => { let i2_3: lean_obj::Obj = i2_2.ctor().expect(
        "a constructor").field(0).clone(); let i2_4: lean_obj::Obj = i2_2.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |i2_5: u64| { let i2_6: u64 = lean_types::hash_eq::mix_hash(i2_1, i2_5); let i2_7: u64 = { let (i3_1,
        i3_2,): (u64, lean_obj::Obj,) = (i2_6, i2_4.clone(),);  match i3_2.unbox().unwrap_or_else(|| usize::from(
        i3_2.tag().expect("an object"))) { 0 => {  i3_1 } 1 => { let i3_3: lean_obj::Obj = i3_2.ctor().expect(
        "a constructor").field(0).clone(); let i3_4: lean_obj::Obj = i3_2.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |i3_5: u64| { let i3_6: u64 = lean_types::hash_eq::mix_hash(i3_1, i3_5);
        let i3_7: u64 = call_l_list_foldl_at_00lean_compiler_lcnf_insthashablesignature_hash_spec_0(i3_6, &i3_4); i3_7 };
        match i3_3.unbox().unwrap_or_else(|| usize::from(i3_3.tag().expect(
        "an object"))) { 0 => { let i3_8: u64 = 1723u64; jp_1(i3_8) } _ => { let i3_9: u64 = { let c = i3_3.ctor().expect(
        "a constructor"); c.u64(8 * (2 - c.num_objs()) + 0) }; jp_1(i3_9) } } } _ => unreachable!(
        "a constructor the case lists") } }; i2_7 }; match i2_3.unbox().unwrap_or_else(|| usize::from(i2_3.tag().expect(
        "an object"))) { 0 => { let i2_8: u64 = 1723u64; jp_1(i2_8) } _ => { let i2_9: u64 = { let c = i2_3.ctor().expect(
        "a constructor"); c.u64(8 * (2 - c.num_objs()) + 0) }; jp_1(i2_9) } } } _ => unreachable!(
        "a constructor the case lists") } }; i1_7 }; match i1_3.unbox().unwrap_or_else(|| usize::from(i1_3.tag().expect(
        "an object"))) { 0 => { let i1_8: u64 = 1723u64; jp_1(i1_8) } _ => { let i1_9: u64 = { let c = i1_3.ctor().expect(
        "a constructor"); c.u64(8 * (2 - c.num_objs()) + 0) }; jp_1(i1_9) } } } _ => unreachable!(
        "a constructor the case lists") } }; let x_19: u64 = lean_types::hash_eq::mix_hash(x_16, x_18);
        let x_20: u64 = call_l_lean_expr_hash(&x_4); let x_21: u64 = lean_types::hash_eq::mix_hash(x_19, x_20);
        let x_22: lean_obj::Obj = lean_obj::Obj::boxed(0); let x_23: lean_obj::Obj = lean_obj::Value::into_obj(
        lean_obj::Nat::from_u64(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_5)).len() as u64)); let x_24: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_22)) < <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_23)));
        match x_24 as usize { 0 => {  jp_1(x_21, x_17) } 1 => { let x_25: usize = 0usize;
        let x_26: usize = <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_23)).land(&lean_obj::Nat::from_u64(u64::MAX)).to_u64().expect("masked") as usize; let x_27: u64 = { let (i1_1,
        i1_2, i1_3, i1_4,): (lean_obj::Obj, usize, usize, u64,) = (x_5.clone(), x_25, x_26, x_17,);
        let i1_5: u8 = u8::from(i1_2 == i1_3);
        match i1_5 as usize { 0 => { let i1_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_1)).get(i1_2).expect("an index in bounds").clone();
        let i1_7: lean_obj::Obj = i1_6.ctor().expect("a constructor").field(0).clone();
        let i1_8: lean_obj::Obj = i1_6.ctor().expect("a constructor").field(2).clone();
        let i1_9: u64 = call_l_lean_insthashablefvarid_hash(&i1_7); let i1_10: u64 = call_l_lean_expr_hash(&i1_8);
        let i1_11: u64 = lean_types::hash_eq::mix_hash(i1_9, i1_10); let i1_12: u64 = lean_types::hash_eq::mix_hash(i1_4,
        i1_11); let i1_13: usize = 1usize; let i1_14: usize = i1_2.wrapping_add(i1_13); let i1_15: u64 = { let (i2_1,
        i2_2, i2_3, i2_4,): (lean_obj::Obj, usize, usize, u64,) = (i1_1.clone(), i1_14, i1_3, i1_12,);
        let i2_5: u8 = u8::from(i2_2 == i2_3);
        match i2_5 as usize { 0 => { let i2_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_1)).get(i2_2).expect("an index in bounds").clone();
        let i2_7: lean_obj::Obj = i2_6.ctor().expect("a constructor").field(0).clone();
        let i2_8: lean_obj::Obj = i2_6.ctor().expect("a constructor").field(2).clone();
        let i2_9: u64 = call_l_lean_insthashablefvarid_hash(&i2_7); let i2_10: u64 = call_l_lean_expr_hash(&i2_8);
        let i2_11: u64 = lean_types::hash_eq::mix_hash(i2_9, i2_10); let i2_12: u64 = lean_types::hash_eq::mix_hash(i2_4,
        i2_11); let i2_13: usize = 1usize; let i2_14: usize = i2_2.wrapping_add(i2_13); let i2_15: u64 = { let (i3_1,
        i3_2, i3_3, i3_4,): (lean_obj::Obj, usize, usize, u64,) = (i2_1.clone(), i2_14, i2_3, i2_12,);
        let i3_5: u8 = u8::from(i3_2 == i3_3);
        match i3_5 as usize { 0 => { let i3_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i3_1)).get(i3_2).expect("an index in bounds").clone();
        let i3_7: lean_obj::Obj = i3_6.ctor().expect("a constructor").field(0).clone();
        let i3_8: lean_obj::Obj = i3_6.ctor().expect("a constructor").field(2).clone();
        let i3_9: u64 = call_l_lean_insthashablefvarid_hash(&i3_7); let i3_10: u64 = call_l_lean_expr_hash(&i3_8);
        let i3_11: u64 = lean_types::hash_eq::mix_hash(i3_9, i3_10); let i3_12: u64 = lean_types::hash_eq::mix_hash(i3_4,
        i3_11); let i3_13: usize = 1usize; let i3_14: usize = i3_2.wrapping_add(i3_13); let i3_15: u64 = { let (i4_1,
        i4_2, i4_3, i4_4,): (lean_obj::Obj, usize, usize, u64,) = (i3_1.clone(), i3_14, i3_3, i3_12,);
        let i4_5: u8 = u8::from(i4_2 == i4_3);
        match i4_5 as usize { 0 => { let i4_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i4_1)).get(i4_2).expect("an index in bounds").clone();
        let i4_7: lean_obj::Obj = i4_6.ctor().expect("a constructor").field(0).clone();
        let i4_8: lean_obj::Obj = i4_6.ctor().expect("a constructor").field(2).clone();
        let i4_9: u64 = call_l_lean_insthashablefvarid_hash(&i4_7); let i4_10: u64 = call_l_lean_expr_hash(&i4_8);
        let i4_11: u64 = lean_types::hash_eq::mix_hash(i4_9, i4_10); let i4_12: u64 = lean_types::hash_eq::mix_hash(i4_4,
        i4_11); let i4_13: usize = 1usize; let i4_14: usize = i4_2.wrapping_add(i4_13);
        let i4_15: u64 = call_l_private_init_data_array_basic_0_array_foldlmunsafe_fold_at_00lean_compiler_lcnf_hashparams_spec_0(
        &i4_1, i4_14, i4_3, i4_12); i4_15 } 1 => {  i4_4 } _ => unreachable!("a constructor the case lists") } };
        i3_15 } 1 => {  i3_4 } _ => unreachable!("a constructor the case lists") } };
        i2_15 } 1 => {  i2_4 } _ => unreachable!("a constructor the case lists") } };
        i1_15 } 1 => {  i1_4 } _ => unreachable!("a constructor the case lists") } }; jp_1(x_21,
        x_27) } _ => unreachable!("a constructor the case lists") } };
    match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect("an object"))) { 0 => { let x_28: u64 = 1723u64;
        jp_2(x_28) } _ => { let x_29: u64 = { let c = x_2.ctor().expect("a constructor"); c.u64(8 * (
        2 - c.num_objs()) + 0) }; jp_2(x_29) } }
}
/// `List.foldl._at_.Lean.Compiler.LCNF.instHashableSignature.hash.spec_0`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "List.foldl._at_.Lean.Compiler.LCNF.instHashableSignature.hash.spec_0",
    boxed,
    types(x0 = "u64", x1 = "&lean_obj::Obj")
)]
pub fn list_foldl_at_lean_compiler_lcnf_inst_hashable_signature_hash_spec_0<A1: lean_types::BoxedScalar,
        A2: lean_obj::Value>(x_1: A1, x_2: &A2) -> u64 {
    let x_1: u64 = lean_types::BoxedScalar::to_bits(x_1) as u64;
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 0 => {  x_1 } 1 => { let x_3: lean_obj::Obj = x_2.ctor().expect("a constructor").field(
        0).clone(); let x_4: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |x_5: u64| { let x_6: u64 = lean_types::hash_eq::mix_hash(x_1, x_5); let x_7: u64 = { let (i1_1,
        i1_2,): (u64, lean_obj::Obj,) = (x_6, x_4.clone(),);  match i1_2.unbox().unwrap_or_else(|| usize::from(
        i1_2.tag().expect("an object"))) { 0 => {  i1_1 } 1 => { let i1_3: lean_obj::Obj = i1_2.ctor().expect(
        "a constructor").field(0).clone(); let i1_4: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |i1_5: u64| { let i1_6: u64 = lean_types::hash_eq::mix_hash(i1_1, i1_5); let i1_7: u64 = { let (i2_1,
        i2_2,): (u64, lean_obj::Obj,) = (i1_6, i1_4.clone(),);  match i2_2.unbox().unwrap_or_else(|| usize::from(
        i2_2.tag().expect("an object"))) { 0 => {  i2_1 } 1 => { let i2_3: lean_obj::Obj = i2_2.ctor().expect(
        "a constructor").field(0).clone(); let i2_4: lean_obj::Obj = i2_2.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |i2_5: u64| { let i2_6: u64 = lean_types::hash_eq::mix_hash(i2_1, i2_5); let i2_7: u64 = { let (i3_1,
        i3_2,): (u64, lean_obj::Obj,) = (i2_6, i2_4.clone(),);  match i3_2.unbox().unwrap_or_else(|| usize::from(
        i3_2.tag().expect("an object"))) { 0 => {  i3_1 } 1 => { let i3_3: lean_obj::Obj = i3_2.ctor().expect(
        "a constructor").field(0).clone(); let i3_4: lean_obj::Obj = i3_2.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |i3_5: u64| { let i3_6: u64 = lean_types::hash_eq::mix_hash(i3_1, i3_5);
        let i3_7: u64 = call_l_list_foldl_at_00lean_compiler_lcnf_insthashablesignature_hash_spec_0(i3_6, &i3_4); i3_7 };
        match i3_3.unbox().unwrap_or_else(|| usize::from(i3_3.tag().expect(
        "an object"))) { 0 => { let i3_8: u64 = 1723u64; jp_1(i3_8) } _ => { let i3_9: u64 = { let c = i3_3.ctor().expect(
        "a constructor"); c.u64(8 * (2 - c.num_objs()) + 0) }; jp_1(i3_9) } } } _ => unreachable!(
        "a constructor the case lists") } }; i2_7 }; match i2_3.unbox().unwrap_or_else(|| usize::from(i2_3.tag().expect(
        "an object"))) { 0 => { let i2_8: u64 = 1723u64; jp_1(i2_8) } _ => { let i2_9: u64 = { let c = i2_3.ctor().expect(
        "a constructor"); c.u64(8 * (2 - c.num_objs()) + 0) }; jp_1(i2_9) } } } _ => unreachable!(
        "a constructor the case lists") } }; i1_7 }; match i1_3.unbox().unwrap_or_else(|| usize::from(i1_3.tag().expect(
        "an object"))) { 0 => { let i1_8: u64 = 1723u64; jp_1(i1_8) } _ => { let i1_9: u64 = { let c = i1_3.ctor().expect(
        "a constructor"); c.u64(8 * (2 - c.num_objs()) + 0) }; jp_1(i1_9) } } } _ => unreachable!(
        "a constructor the case lists") } }; x_7 }; match x_3.unbox().unwrap_or_else(|| usize::from(x_3.tag().expect(
        "an object"))) { 0 => { let x_8: u64 = 1723u64; jp_1(x_8) } _ => { let x_9: u64 = { let c = x_3.ctor().expect(
        "a constructor"); c.u64(8 * (2 - c.num_objs()) + 0) }; jp_1(x_9) } } } _ => unreachable!(
        "a constructor the case lists") }
}
/// `_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.Lean.Compiler.LCNF.hashParams.spec_0`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.Lean.Compiler.LCNF.hashParams.spec_0",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "usize", x2 = "usize", x3 = "u64")
)]
pub fn _private_init_data_array_basic_0_array_foldl_munsafe_fold_at_lean_compiler_lcnf_hash_params_spec_0<A1: lean_obj::Value,
        A2: lean_types::BoxedScalar, A3: lean_types::BoxedScalar, A4: lean_types::BoxedScalar>(x_1: &A1, x_2: A2, x_3: A3,
        x_4: A4) -> u64 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: usize = lean_types::BoxedScalar::to_bits(x_2) as usize;
    let x_3: usize = lean_types::BoxedScalar::to_bits(x_3) as usize;
    let x_4: u64 = lean_types::BoxedScalar::to_bits(x_4) as u64;
    let x_5: u8 = u8::from(x_2 == x_3);
    match x_5 as usize { 0 => { let x_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1)).get(x_2).expect("an index in bounds").clone();
        let x_7: lean_obj::Obj = x_6.ctor().expect("a constructor").field(0).clone();
        let x_8: lean_obj::Obj = x_6.ctor().expect("a constructor").field(2).clone();
        let x_9: u64 = call_l_lean_insthashablefvarid_hash(&x_7); let x_10: u64 = call_l_lean_expr_hash(&x_8);
        let x_11: u64 = lean_types::hash_eq::mix_hash(x_9, x_10); let x_12: u64 = lean_types::hash_eq::mix_hash(x_4,
        x_11); let x_13: usize = 1usize; let x_14: usize = x_2.wrapping_add(x_13); let x_15: u64 = { let (i1_1, i1_2,
        i1_3, i1_4,): (lean_obj::Obj, usize, usize, u64,) = (x_1.clone(), x_14, x_3, x_12,); let i1_5: u8 = u8::from(
        i1_2 == i1_3);
        match i1_5 as usize { 0 => { let i1_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_1)).get(i1_2).expect("an index in bounds").clone();
        let i1_7: lean_obj::Obj = i1_6.ctor().expect("a constructor").field(0).clone();
        let i1_8: lean_obj::Obj = i1_6.ctor().expect("a constructor").field(2).clone();
        let i1_9: u64 = call_l_lean_insthashablefvarid_hash(&i1_7); let i1_10: u64 = call_l_lean_expr_hash(&i1_8);
        let i1_11: u64 = lean_types::hash_eq::mix_hash(i1_9, i1_10); let i1_12: u64 = lean_types::hash_eq::mix_hash(i1_4,
        i1_11); let i1_13: usize = 1usize; let i1_14: usize = i1_2.wrapping_add(i1_13); let i1_15: u64 = { let (i2_1,
        i2_2, i2_3, i2_4,): (lean_obj::Obj, usize, usize, u64,) = (i1_1.clone(), i1_14, i1_3, i1_12,);
        let i2_5: u8 = u8::from(i2_2 == i2_3);
        match i2_5 as usize { 0 => { let i2_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_1)).get(i2_2).expect("an index in bounds").clone();
        let i2_7: lean_obj::Obj = i2_6.ctor().expect("a constructor").field(0).clone();
        let i2_8: lean_obj::Obj = i2_6.ctor().expect("a constructor").field(2).clone();
        let i2_9: u64 = call_l_lean_insthashablefvarid_hash(&i2_7); let i2_10: u64 = call_l_lean_expr_hash(&i2_8);
        let i2_11: u64 = lean_types::hash_eq::mix_hash(i2_9, i2_10); let i2_12: u64 = lean_types::hash_eq::mix_hash(i2_4,
        i2_11); let i2_13: usize = 1usize; let i2_14: usize = i2_2.wrapping_add(i2_13); let i2_15: u64 = { let (i3_1,
        i3_2, i3_3, i3_4,): (lean_obj::Obj, usize, usize, u64,) = (i2_1.clone(), i2_14, i2_3, i2_12,);
        let i3_5: u8 = u8::from(i3_2 == i3_3);
        match i3_5 as usize { 0 => { let i3_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i3_1)).get(i3_2).expect("an index in bounds").clone();
        let i3_7: lean_obj::Obj = i3_6.ctor().expect("a constructor").field(0).clone();
        let i3_8: lean_obj::Obj = i3_6.ctor().expect("a constructor").field(2).clone();
        let i3_9: u64 = call_l_lean_insthashablefvarid_hash(&i3_7); let i3_10: u64 = call_l_lean_expr_hash(&i3_8);
        let i3_11: u64 = lean_types::hash_eq::mix_hash(i3_9, i3_10); let i3_12: u64 = lean_types::hash_eq::mix_hash(i3_4,
        i3_11); let i3_13: usize = 1usize; let i3_14: usize = i3_2.wrapping_add(i3_13); let i3_15: u64 = { let (i4_1,
        i4_2, i4_3, i4_4,): (lean_obj::Obj, usize, usize, u64,) = (i3_1.clone(), i3_14, i3_3, i3_12,);
        let i4_5: u8 = u8::from(i4_2 == i4_3);
        match i4_5 as usize { 0 => { let i4_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i4_1)).get(i4_2).expect("an index in bounds").clone();
        let i4_7: lean_obj::Obj = i4_6.ctor().expect("a constructor").field(0).clone();
        let i4_8: lean_obj::Obj = i4_6.ctor().expect("a constructor").field(2).clone();
        let i4_9: u64 = call_l_lean_insthashablefvarid_hash(&i4_7); let i4_10: u64 = call_l_lean_expr_hash(&i4_8);
        let i4_11: u64 = lean_types::hash_eq::mix_hash(i4_9, i4_10); let i4_12: u64 = lean_types::hash_eq::mix_hash(i4_4,
        i4_11); let i4_13: usize = 1usize; let i4_14: usize = i4_2.wrapping_add(i4_13);
        let i4_15: u64 = call_l_private_init_data_array_basic_0_array_foldlmunsafe_fold_at_00lean_compiler_lcnf_hashparams_spec_0(
        &i4_1, i4_14, i4_3, i4_12); i4_15 } 1 => {  i4_4 } _ => unreachable!("a constructor the case lists") } };
        i3_15 } 1 => {  i3_4 } _ => unreachable!("a constructor the case lists") } };
        i2_15 } 1 => {  i2_4 } _ => unreachable!("a constructor the case lists") } };
        i1_15 } 1 => {  i1_4 } _ => unreachable!("a constructor the case lists") } };
        x_15 } 1 => {  x_4 } _ => unreachable!("a constructor the case lists") }
}
}
lean_obj::import! {
    fn call_l_lean_compiler_insthashableinlineattributekind_hash(
        a0: u8) -> u64 = "l_Lean_Compiler_instHashableInlineAttributeKind_hash";
    fn call_l_lean_compiler_lcnf_hashcode(a0: u8, a1: &lean_obj::Obj) -> u64 = "l_Lean_Compiler_LCNF_hashCode";
    fn call_l_lean_compiler_lcnf_insthashabledeclvalue_hash(a0: u8,
        a1: &lean_obj::Obj) -> u64 = "l_Lean_Compiler_LCNF_instHashableDeclValue_hash";
    fn call_l_lean_compiler_lcnf_insthashablesignature_hash_redarg(
        a0: &lean_obj::Obj) -> u64 = "l_Lean_Compiler_LCNF_instHashableSignature_hash___redArg";
    fn call_l_lean_expr_hash(a0: &lean_obj::Obj) -> u64 = "l_Lean_Expr_hash";
    fn call_l_lean_insthashableexternattrdata_hash(a0: &lean_obj::Obj) -> u64 = "l_Lean_instHashableExternAttrData_hash";
    fn call_l_lean_insthashablefvarid_hash(a0: &lean_obj::Obj) -> u64 = "l_Lean_instHashableFVarId_hash";
    fn call_l_list_foldl_at_00lean_compiler_lcnf_insthashablesignature_hash_spec_0(a0: u64,
        a1: &lean_obj::Obj) -> u64 = "l_List_foldl___at___00Lean_Compiler_LCNF_instHashableSignature_hash_spec__0";
    fn call_l_private_init_data_array_basic_0_array_foldlmunsafe_fold_at_00lean_compiler_lcnf_hashparams_spec_0(
        a0: &lean_obj::Obj, a1: usize, a2: usize,
        a3: u64) -> u64 = "l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashParams_spec__0";
    pap fn pap_l_lean_compiler_lcnf_insthashabledecl_hash_boxed_1(
        a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instHashableDecl_hash___boxed" / 2;
    pap fn pap_l_lean_compiler_lcnf_insthashabledeclvalue_hash_boxed_1(
        a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instHashableDeclValue_hash___boxed" / 2;
    pap fn pap_l_lean_compiler_lcnf_insthashablesignature_hash_boxed_1(
        a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instHashableSignature_hash___boxed" / 2;
}

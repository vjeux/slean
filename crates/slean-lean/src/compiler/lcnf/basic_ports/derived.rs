//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Compiler.LCNF.instInhabitedAlt.default_1`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedAlt.default_1", boxed, red_arg(void), red_arg_boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_inhabited_alt_default_1<P0>(_p0: P0, ) -> lean_types::lean::compiler::lcnf::basic::Alt {
    <lean_types::lean::compiler::lcnf::basic::Alt as Inhabited>::default_value()
}
/// `Lean.Compiler.LCNF.instInhabitedCases.default_1`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedCases.default_1", boxed, red_arg(void), red_arg_boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_inhabited_cases_default_1<P0>(_p0: P0,
        ) -> lean_types::lean::compiler::lcnf::basic::Cases {
    <lean_types::lean::compiler::lcnf::basic::Cases as Inhabited>::default_value()
}
/// `Lean.Compiler.LCNF.instInhabitedCode.default_1`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedCode.default_1", boxed, red_arg(void), red_arg_boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_inhabited_code_default_1<P0>(_p0: P0, ) -> lean_types::lean::compiler::lcnf::basic::Code {
    <lean_types::lean::compiler::lcnf::basic::Code as Inhabited>::default_value()
}
/// `Lean.Compiler.LCNF.instInhabitedFunDecl.default_1`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedFunDecl.default_1", boxed, red_arg(void), red_arg_boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_inhabited_fun_decl_default_1<P0>(_p0: P0,
        ) -> lean_types::lean::compiler::lcnf::basic::FunDecl {
    <lean_types::lean::compiler::lcnf::basic::FunDecl as Inhabited>::default_value()
}
/// `Lean.Compiler.LCNF.instInhabitedCases`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedCases", boxed, red_arg(void), red_arg_boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_inhabited_cases<A1>(_x_1: A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCASES_DEFAULT__1___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Compiler.LCNF.instInhabitedParam`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedParam", boxed, red_arg(void), red_arg_boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_inhabited_param<A1>(_x_1: A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDPARAM_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Compiler.LCNF.instInhabitedLetDecl`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedLetDecl", boxed, red_arg(void), red_arg_boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_inhabited_let_decl<A1>(_x_1: A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDLETDECL_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Compiler.LCNF.instInhabitedDeclValue`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedDeclValue", boxed, red_arg(void), red_arg_boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_inhabited_decl_value<A1>(_x_1: A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLVALUE_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Compiler.LCNF.instInhabitedSignature`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedSignature", boxed, red_arg(void), red_arg_boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_inhabited_signature<A1>(_x_1: A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGNATURE_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Compiler.LCNF.instInhabitedLetValue`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedLetValue", boxed, red_arg(void), red_arg_boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_inhabited_let_value<A1>(_x_1: A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDLETVALUE_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Compiler.LCNF.instInhabitedDecl`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedDecl", boxed, red_arg(void), red_arg_boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_inhabited_decl<A1>(_x_1: A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECL_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Compiler.LCNF.instInhabitedCode`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedCode", boxed, red_arg(void), red_arg_boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_inhabited_code<A1>(_x_1: A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCODE_DEFAULT__1___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Compiler.LCNF.instInhabitedAlt`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedAlt", boxed, red_arg(void), red_arg_boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_inhabited_alt<A1>(_x_1: A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDALT_DEFAULT__1___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Compiler.LCNF.instInhabitedCodeDecl`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedCodeDecl", boxed, red_arg(void), red_arg_boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_inhabited_code_decl<A1>(_x_1: A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCODEDECL_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Compiler.LCNF.instInhabitedArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedArg", boxed, red_arg(void), red_arg_boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_inhabited_arg<A1>(_x_1: A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    x_2
}
/// `Lean.Compiler.LCNF.instInhabitedFunDecl`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedFunDecl", boxed, red_arg(void), red_arg_boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_inhabited_fun_decl<A1>(_x_1: A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDFUNDECL_DEFAULT__1___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Compiler.LCNF.instBEqArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instBEqArg", boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_beq_arg<A1: lean_types::BoxedScalar>(x_1: A1) -> lean_obj::Obj {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_compiler_lcnf_instbeqarg_beq_boxed_1(x_2.clone()));
    x_3
}
/// `Lean.Compiler.LCNF.instBEqDecl`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instBEqDecl", boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_beq_decl<A1: lean_types::BoxedScalar>(x_1: A1) -> lean_obj::Obj {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_compiler_lcnf_instbeqdecl_beq_boxed_1(x_2.clone()));
    x_3
}
/// `Lean.Compiler.LCNF.instBEqDecl.beq`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instBEqDecl.beq", boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity", x1 = "&lean_types::lean::compiler::lcnf::basic::Decl", x2 = "&lean_types::lean::compiler::lcnf::basic::Decl"))]
pub fn lean_compiler_lcnf_inst_beq_decl_beq<A1: lean_types::BoxedScalar, A2: lean_obj::Value, A3: lean_obj::Value>(
        x_1: A1, x_2: &A2, x_3: &A3) -> bool {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: &lean_obj::Obj = lean_obj::Value::as_obj(x_3);
    let x_4: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
    let x_5: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone();
    let x_6: u8 = { let c = x_2.ctor().expect("a constructor"); c.u8(8 * (3 - c.num_objs()) + 0) };
    let x_7: lean_obj::Obj = x_2.ctor().expect("a constructor").field(2).clone();
    let x_8: lean_obj::Obj = x_3.ctor().expect("a constructor").field(0).clone();
    let x_9: lean_obj::Obj = x_3.ctor().expect("a constructor").field(1).clone();
    let x_10: u8 = { let c = x_3.ctor().expect("a constructor"); c.u8(8 * (3 - c.num_objs()) + 0) };
    let x_11: lean_obj::Obj = x_3.ctor().expect("a constructor").field(2).clone();
    let x_12: u8 = call_l_lean_compiler_lcnf_instbeqsignature_beq_redarg(&x_4, &x_8);
    (match x_12 as usize { 0 => {  x_12 } 1 => { let x_13: u8 = call_l_lean_compiler_lcnf_instbeqdeclvalue_beq(x_1, &x_5,
        &x_9);
        match x_13 as usize { 0 => {  x_13 } 1 => {  match x_10 as usize { 0 => {  match x_6 as usize { 0 => { let x_14: u8 = { let (
        i1_1, i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (x_7.clone(), x_11.clone(),);  match i1_1.unbox().unwrap_or_else(
        || usize::from(i1_1.tag().expect("an object"))) { 0 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(
        i1_2.tag().expect("an object"))) { 0 => { let i1_3: u8 = 1u8; i1_3 } 1 => { let i1_4: u8 = 0u8;
        i1_4 } _ => unreachable!("a constructor the case lists") } } 1 => {  match i1_2.unbox().unwrap_or_else(
        || usize::from(i1_2.tag().expect("an object"))) { 0 => { let i1_5: u8 = 0u8;
        i1_5 } 1 => { let i1_6: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(0).clone();
        let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(0).clone();
        let i1_8: u8 = <lean_types::Boxed<u8> as lean_types::BoxedApi<u8>>::get(
        <lean_types::Boxed<u8> as lean_obj::Value>::cast_ref(&i1_6.clone()));
        let i1_9: u8 = <lean_types::Boxed<u8> as lean_types::BoxedApi<u8>>::get(
        <lean_types::Boxed<u8> as lean_obj::Value>::cast_ref(&i1_7.clone()));
        let i1_10: u8 = call_l_lean_compiler_instbeqinlineattributekind_beq(i1_8, i1_9); i1_10 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
        x_14 } 1 => {  x_10 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  match x_6 as usize { 0 => {  x_6 } 1 => { let x_15: u8 = { let (i1_1,
        i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (x_7.clone(), x_11.clone(),);  match i1_1.unbox().unwrap_or_else(
        || usize::from(i1_1.tag().expect("an object"))) { 0 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(
        i1_2.tag().expect("an object"))) { 0 => { let i1_3: u8 = 1u8; i1_3 } 1 => { let i1_4: u8 = 0u8;
        i1_4 } _ => unreachable!("a constructor the case lists") } } 1 => {  match i1_2.unbox().unwrap_or_else(
        || usize::from(i1_2.tag().expect("an object"))) { 0 => { let i1_5: u8 = 0u8;
        i1_5 } 1 => { let i1_6: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(0).clone();
        let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(0).clone();
        let i1_8: u8 = <lean_types::Boxed<u8> as lean_types::BoxedApi<u8>>::get(
        <lean_types::Boxed<u8> as lean_obj::Value>::cast_ref(&i1_6.clone()));
        let i1_9: u8 = <lean_types::Boxed<u8> as lean_types::BoxedApi<u8>>::get(
        <lean_types::Boxed<u8> as lean_obj::Value>::cast_ref(&i1_7.clone()));
        let i1_10: u8 = call_l_lean_compiler_instbeqinlineattributekind_beq(i1_8, i1_9); i1_10 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
        x_15 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }) != 0
}
/// `Lean.Compiler.LCNF.instBEqDeclValue`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instBEqDeclValue", boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_beq_decl_value<A1: lean_types::BoxedScalar>(x_1: A1) -> lean_obj::Obj {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_compiler_lcnf_instbeqdeclvalue_beq_boxed_1(
        x_2.clone()));
    x_3
}
/// `Lean.Compiler.LCNF.instBEqDeclValue.beq`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instBEqDeclValue.beq", boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity", x1 = "&lean_types::lean::compiler::lcnf::basic::DeclValue", x2 = "&lean_types::lean::compiler::lcnf::basic::DeclValue"))]
pub fn lean_compiler_lcnf_inst_beq_decl_value_beq<A1: lean_types::BoxedScalar, A2: lean_obj::Value, A3: lean_obj::Value>(
        x_1: A1, x_2: &A2, x_3: &A3) -> bool {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: &lean_obj::Obj = lean_obj::Value::as_obj(x_3);
    (match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 0 => {  match x_3.unbox().unwrap_or_else(|| usize::from(x_3.tag().expect(
        "an object"))) { 0 => { let x_4: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let x_5: lean_obj::Obj = x_3.ctor().expect("a constructor").field(0).clone();
        let x_6: u8 = call_l_private_lean_compiler_lcnf_basic_0_lean_compiler_lcnf_eqimp(x_1, &x_4, &x_5);
        x_6 } _ => { let x_7: u8 = 0u8; x_7 } } } 1 => {  match x_3.unbox().unwrap_or_else(|| usize::from(
        x_3.tag().expect("an object"))) { 1 => { let x_8: lean_obj::Obj = x_2.ctor().expect("a constructor").field(
        0).clone(); let x_9: lean_obj::Obj = x_3.ctor().expect("a constructor").field(0).clone();
        let x_10: u8 = call_l_lean_instbeqexternattrdata_beq(&x_8, &x_9); x_10 } _ => { let x_11: u8 = 0u8;
        x_11 } } } _ => unreachable!("a constructor the case lists") }) != 0
}
/// `Lean.Compiler.LCNF.instBEqLetDecl`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instBEqLetDecl", boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_beq_let_decl<A1: lean_types::BoxedScalar>(x_1: A1) -> lean_obj::Obj {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_compiler_lcnf_instbeqletdecl_beq_boxed_1(x_2.clone()));
    x_3
}
/// `Lean.Compiler.LCNF.instBEqLetValue`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instBEqLetValue", boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_beq_let_value<A1: lean_types::BoxedScalar>(x_1: A1) -> lean_obj::Obj {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_compiler_lcnf_instbeqletvalue_beq_boxed_1(
        x_2.clone()));
    x_3
}
/// `Lean.Compiler.LCNF.instBEqParam`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instBEqParam", boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_beq_param<A1: lean_types::BoxedScalar>(x_1: A1) -> lean_obj::Obj {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_compiler_lcnf_instbeqparam_beq_boxed_1(x_2.clone()));
    x_3
}
/// `Lean.Compiler.LCNF.instBEqSignature`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instBEqSignature", boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_beq_signature<A1: lean_types::BoxedScalar>(x_1: A1) -> lean_obj::Obj {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_compiler_lcnf_instbeqsignature_beq_boxed_1(
        x_2.clone()));
    x_3
}
/// `Lean.Compiler.LCNF.instBEqSignature.beq._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.instBEqSignature.beq._redArg",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj")
)]
pub fn lean_compiler_lcnf_inst_beq_signature_beq_red_arg<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1,
        x_2: &A2) -> u8 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
    let x_4: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
    let x_5: lean_obj::Obj = x_1.ctor().expect("a constructor").field(2).clone();
    let x_6: lean_obj::Obj = x_1.ctor().expect("a constructor").field(3).clone();
    let x_7: u8 = { let c = x_1.ctor().expect("a constructor"); c.u8(8 * (4 - c.num_objs()) + 0) };
    let x_8: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
    let x_9: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone();
    let x_10: lean_obj::Obj = x_2.ctor().expect("a constructor").field(2).clone();
    let x_11: lean_obj::Obj = x_2.ctor().expect("a constructor").field(3).clone();
    let x_12: u8 = { let c = x_2.ctor().expect("a constructor"); c.u8(8 * (4 - c.num_objs()) + 0) };
    let x_13: u8 = u8::from(lean_types::derive::BEq::beq(<lean_types::init::prelude::Name as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3)),
        <lean_types::init::prelude::Name as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_8))));
    match x_13 as usize { 0 => {  x_13 } 1 => { let x_14: u8 = call_l_list_beq_at_00lean_compiler_lcnf_instbeqsignature_beq_spec_0(
        &x_4, &x_9); match x_14 as usize { 0 => {  x_14 } 1 => { let x_15: u8 = u8::from(lean_types::derive::BEq::beq(
        <lean_types::lean::expr::Expr as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_5)),
        <lean_types::lean::expr::Expr as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_10)))); match x_15 as usize { 0 => {  x_15 } 1 => { let x_16: lean_obj::Obj = lean_obj::Value::into_obj(
        lean_obj::Nat::from_u64(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6)).len() as u64));
        let x_17: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_11)).len() as u64)); let x_18: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_16)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_17)));
        match x_18 as usize { 0 => {  x_18 } 1 => { let x_19: u8 = { let (i1_1, i1_2, i1_3,): (lean_obj::Obj,
        lean_obj::Obj, lean_obj::Obj,) = (x_6.clone(), x_11.clone(), x_16.clone(),);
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
        &i1_1)).get(i as usize)).expect("an index in bounds").clone();
        let i1_9: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_7)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_2)).get(i as usize)).expect("an index in bounds").clone(); let i1_10: u8 = { let (i2_1, i2_2,): (
        lean_obj::Obj, lean_obj::Obj,) = (i1_8.clone(), i1_9.clone(),); let i2_3: lean_obj::Obj = i2_1.ctor().expect(
        "a constructor").field(0).clone(); let i2_4: lean_obj::Obj = i2_1.ctor().expect("a constructor").field(1).clone();
        let i2_5: lean_obj::Obj = i2_1.ctor().expect("a constructor").field(2).clone();
        let i2_6: u8 = { let c = i2_1.ctor().expect("a constructor"); c.u8(8 * (3 - c.num_objs()) + 0) };
        let i2_7: lean_obj::Obj = i2_2.ctor().expect("a constructor").field(0).clone();
        let i2_8: lean_obj::Obj = i2_2.ctor().expect("a constructor").field(1).clone();
        let i2_9: lean_obj::Obj = i2_2.ctor().expect("a constructor").field(2).clone();
        let i2_10: u8 = { let c = i2_2.ctor().expect("a constructor"); c.u8(8 * (3 - c.num_objs()) + 0) };
        let i2_11: u8 = call_l_lean_instbeqfvarid_beq(&i2_3, &i2_7);
        match i2_11 as usize { 0 => {  i2_11 } 1 => { let i2_12: u8 = u8::from(lean_types::derive::BEq::beq(
        <lean_types::init::prelude::Name as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i2_4)), <lean_types::init::prelude::Name as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_8))));
        match i2_12 as usize { 0 => {  i2_12 } 1 => { let i2_13: u8 = u8::from(lean_types::derive::BEq::beq(
        <lean_types::lean::expr::Expr as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_5)),
        <lean_types::lean::expr::Expr as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i2_9))));
        match i2_13 as usize { 0 => {  i2_13 } 1 => {  match i2_10 as usize { 0 => {  match i2_6 as usize { 0 => {  i2_13 } 1 => {  i2_10 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  i2_6 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
        match i1_10 as usize { 0 => {  i1_10 } 1 => { let i1_11: u8 = call_l_array_iseqvaux_at_00_private_lean_compiler_lcnf_basic_0_lean_compiler_lcnf_eqalt_spec_4_redarg(
        &i1_1, &i1_2, i1_7.clone()); i1_11 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } };
        match x_19 as usize { 0 => {  x_19 } 1 => {  match x_12 as usize { 0 => {  match x_7 as usize { 0 => {  x_19 } 1 => {  x_12 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  x_7 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") }
}
/// `Lean.Compiler.LCNF.instDecidableEqPurity`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instDecidableEqPurity", boxed, repr(x0 = u8, x1 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity", x1 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_decidable_eq_purity<A1: lean_types::BoxedScalar, A2: lean_types::BoxedScalar>(x_1: A1,
        x_2: A2) -> bool {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: u8 = lean_types::BoxedScalar::to_bits(x_2) as u8;
    let x_3: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64));
    let x_5: lean_obj::Obj = lean_obj::Obj::boxed(x_2 as usize);
    let x_6: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_5); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64));
    let x_7: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_4)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6)));
    (x_7) != 0
}
/// `Lean.Compiler.LCNF.instHashableArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instHashableArg", boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_hashable_arg<A1: lean_types::BoxedScalar>(x_1: A1) -> lean_obj::Obj {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_compiler_lcnf_insthashablearg_hash_boxed_1(
        x_2.clone()));
    x_3
}
/// `Lean.Compiler.LCNF.instHashableLetValue`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instHashableLetValue", boxed, repr(x0 = u8), types(x0 = "lean_types::lean::compiler::lcnf::basic::Purity"))]
pub fn lean_compiler_lcnf_inst_hashable_let_value<A1: lean_types::BoxedScalar>(x_1: A1) -> lean_obj::Obj {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_compiler_lcnf_insthashableletvalue_hash_boxed_1(
        x_2.clone()));
    x_3
}
/// `Array.isEqvAux._at_._private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.eqAlt.spec_4._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Array.isEqvAux._at_._private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.eqAlt.spec_4._redArg",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn array_is_eqv_aux_at_private_lean_compiler_lcnf_basic_0_lean_compiler_lcnf_eq_alt_spec_4_red_arg<A1: lean_obj::Value,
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
        &x_1)).get(i as usize)).expect("an index in bounds").clone();
        let x_9: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_2)).get(i as usize)).expect("an index in bounds").clone(); let x_10: u8 = { let (i1_1, i1_2,): (lean_obj::Obj,
        lean_obj::Obj,) = (x_8.clone(), x_9.clone(),); let i1_3: lean_obj::Obj = i1_1.ctor().expect(
        "a constructor").field(0).clone(); let i1_4: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(1).clone();
        let i1_5: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(2).clone();
        let i1_6: u8 = { let c = i1_1.ctor().expect("a constructor"); c.u8(8 * (3 - c.num_objs()) + 0) };
        let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(0).clone();
        let i1_8: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(1).clone();
        let i1_9: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(2).clone();
        let i1_10: u8 = { let c = i1_2.ctor().expect("a constructor"); c.u8(8 * (3 - c.num_objs()) + 0) };
        let i1_11: u8 = call_l_lean_instbeqfvarid_beq(&i1_3, &i1_7);
        match i1_11 as usize { 0 => {  i1_11 } 1 => { let i1_12: u8 = u8::from(lean_types::derive::BEq::beq(
        <lean_types::init::prelude::Name as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_4)), <lean_types::init::prelude::Name as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_8))));
        match i1_12 as usize { 0 => {  i1_12 } 1 => { let i1_13: u8 = u8::from(lean_types::derive::BEq::beq(
        <lean_types::lean::expr::Expr as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_5)),
        <lean_types::lean::expr::Expr as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_9))));
        match i1_13 as usize { 0 => {  i1_13 } 1 => {  match i1_10 as usize { 0 => {  match i1_6 as usize { 0 => {  i1_13 } 1 => {  i1_10 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  i1_6 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
        match x_10 as usize { 0 => {  x_10 } 1 => { let x_11: u8 = { let (i1_1, i1_2, i1_3,): (lean_obj::Obj,
        lean_obj::Obj, lean_obj::Obj,) = (x_1.clone(), x_2.clone(), x_7.clone(),);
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
        &i1_1)).get(i as usize)).expect("an index in bounds").clone();
        let i1_9: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_7)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_2)).get(i as usize)).expect("an index in bounds").clone(); let i1_10: u8 = { let (i2_1, i2_2,): (
        lean_obj::Obj, lean_obj::Obj,) = (i1_8.clone(), i1_9.clone(),); let i2_3: lean_obj::Obj = i2_1.ctor().expect(
        "a constructor").field(0).clone(); let i2_4: lean_obj::Obj = i2_1.ctor().expect("a constructor").field(1).clone();
        let i2_5: lean_obj::Obj = i2_1.ctor().expect("a constructor").field(2).clone();
        let i2_6: u8 = { let c = i2_1.ctor().expect("a constructor"); c.u8(8 * (3 - c.num_objs()) + 0) };
        let i2_7: lean_obj::Obj = i2_2.ctor().expect("a constructor").field(0).clone();
        let i2_8: lean_obj::Obj = i2_2.ctor().expect("a constructor").field(1).clone();
        let i2_9: lean_obj::Obj = i2_2.ctor().expect("a constructor").field(2).clone();
        let i2_10: u8 = { let c = i2_2.ctor().expect("a constructor"); c.u8(8 * (3 - c.num_objs()) + 0) };
        let i2_11: u8 = call_l_lean_instbeqfvarid_beq(&i2_3, &i2_7);
        match i2_11 as usize { 0 => {  i2_11 } 1 => { let i2_12: u8 = u8::from(lean_types::derive::BEq::beq(
        <lean_types::init::prelude::Name as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i2_4)), <lean_types::init::prelude::Name as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_8))));
        match i2_12 as usize { 0 => {  i2_12 } 1 => { let i2_13: u8 = u8::from(lean_types::derive::BEq::beq(
        <lean_types::lean::expr::Expr as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_5)),
        <lean_types::lean::expr::Expr as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i2_9))));
        match i2_13 as usize { 0 => {  i2_13 } 1 => {  match i2_10 as usize { 0 => {  match i2_6 as usize { 0 => {  i2_13 } 1 => {  i2_10 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  i2_6 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
        match i1_10 as usize { 0 => {  i1_10 } 1 => { let i1_11: u8 = call_l_array_iseqvaux_at_00_private_lean_compiler_lcnf_basic_0_lean_compiler_lcnf_eqalt_spec_4_redarg(
        &i1_1, &i1_2, i1_7.clone()); i1_11 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } }; x_11 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") }
}
/// `List.beq._at_.Lean.Compiler.LCNF.instBEqSignature.beq.spec_0`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "List.beq._at_.Lean.Compiler.LCNF.instBEqSignature.beq.spec_0",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj")
)]
pub fn list_beq_at_lean_compiler_lcnf_inst_beq_signature_beq_spec_0<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1,
        x_2: &A2) -> u8 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    match x_1.unbox().unwrap_or_else(|| usize::from(x_1.tag().expect(
        "an object"))) { 0 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 0 => { let x_3: u8 = 1u8; x_3 } 1 => { let x_4: u8 = 0u8; x_4 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 0 => { let x_5: u8 = 0u8; x_5 } 1 => { let x_6: lean_obj::Obj = x_1.ctor().expect(
        "a constructor").field(0).clone(); let x_7: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
        let x_8: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let x_9: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone(); let x_10: u8 = u8::from(
        lean_types::derive::BEq::beq(<lean_types::init::prelude::Name as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6)),
        <lean_types::init::prelude::Name as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_8))));
        match x_10 as usize { 0 => {  x_10 } 1 => { let x_11: u8 = call_l_list_beq_at_00lean_compiler_lcnf_instbeqsignature_beq_spec_0(
        &x_7, &x_9); x_11 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") }
}
}
lean_obj::import! {
    fn call_l_array_iseqvaux_at_00_private_lean_compiler_lcnf_basic_0_lean_compiler_lcnf_eqalt_spec_4_redarg(
        a0: &lean_obj::Obj, a1: &lean_obj::Obj,
        a2: lean_obj::Obj) -> u8 = "l_Array_isEqvAux___at___00__private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_eqAlt_spec__4___redArg";
    fn call_l_lean_compiler_instbeqinlineattributekind_beq(a0: u8,
        a1: u8) -> u8 = "l_Lean_Compiler_instBEqInlineAttributeKind_beq";
    fn call_l_lean_compiler_lcnf_instbeqdeclvalue_beq(a0: u8, a1: &lean_obj::Obj,
        a2: &lean_obj::Obj) -> u8 = "l_Lean_Compiler_LCNF_instBEqDeclValue_beq";
    fn call_l_lean_compiler_lcnf_instbeqsignature_beq_redarg(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj) -> u8 = "l_Lean_Compiler_LCNF_instBEqSignature_beq___redArg";
    fn call_l_lean_expr_const_override(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
    fn call_l_lean_instbeqexternattrdata_beq(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj) -> u8 = "l_Lean_instBEqExternAttrData_beq";
    fn call_l_lean_instbeqfvarid_beq(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> u8 = "l_Lean_instBEqFVarId_beq";
    fn call_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
    fn call_l_list_beq_at_00lean_compiler_lcnf_instbeqsignature_beq_spec_0(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj) -> u8 = "l_List_beq___at___00Lean_Compiler_LCNF_instBEqSignature_beq_spec__0";
    fn call_l_private_lean_compiler_lcnf_basic_0_lean_compiler_lcnf_eqimp(a0: u8, a1: &lean_obj::Obj,
        a2: &lean_obj::Obj) -> u8 = "l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_eqImp";
    pap fn pap_l_lean_compiler_lcnf_instbeqarg_beq_boxed_1(
        a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instBEqArg_beq___boxed" / 3;
    pap fn pap_l_lean_compiler_lcnf_instbeqdecl_beq_boxed_1(
        a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instBEqDecl_beq___boxed" / 3;
    pap fn pap_l_lean_compiler_lcnf_instbeqdeclvalue_beq_boxed_1(
        a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instBEqDeclValue_beq___boxed" / 3;
    pap fn pap_l_lean_compiler_lcnf_instbeqletdecl_beq_boxed_1(
        a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instBEqLetDecl_beq___boxed" / 3;
    pap fn pap_l_lean_compiler_lcnf_instbeqletvalue_beq_boxed_1(
        a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instBEqLetValue_beq___boxed" / 3;
    pap fn pap_l_lean_compiler_lcnf_instbeqparam_beq_boxed_1(
        a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instBEqParam_beq___boxed" / 3;
    pap fn pap_l_lean_compiler_lcnf_instbeqsignature_beq_boxed_1(
        a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instBEqSignature_beq___boxed" / 3;
    pap fn pap_l_lean_compiler_lcnf_insthashablearg_hash_boxed_1(
        a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instHashableArg_hash___boxed" / 2;
    pap fn pap_l_lean_compiler_lcnf_insthashableletvalue_hash_boxed_1(
        a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instHashableLetValue_hash___boxed" / 2;
}
lean_obj::global! {
    /// The constant `l_Lean_Compiler_LCNF_instInhabitedLitValue_default`.
    pub static G_L_LEAN_COMPILER_LCNF_INSTINHABITEDLITVALUE_DEFAULT: lean_obj::Obj = "l_Lean_Compiler_LCNF_instInhabitedLitValue_default";
}
lean_types::lean_items! {
/// `Lean.Compiler.LCNF.instInhabitedAlt.default_1._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDALT_DEFAULT__1___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDALT_DEFAULT__1___REDARG___CLOSED__0.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedAlt.default_1._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDALT_DEFAULT__1___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCODE_DEFAULT__1___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(2, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Compiler.LCNF.instInhabitedCases.default_1._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCASES_DEFAULT__1___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCASES_DEFAULT__1___REDARG___CLOSED__1.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedCases.default_1._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCASES_DEFAULT__1___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lean.Compiler.LCNF.instInhabitedCases.default_1._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCASES_DEFAULT__1___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCASES_DEFAULT__1___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDPARAM_DEFAULT___REDARG___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_4: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_3.clone(), x_2.clone(), x_3.clone(), x_1.clone()],
        0).finish();
    x_4
});
/// `Lean.Compiler.LCNF.instInhabitedCodeDecl.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCODEDECL_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCODEDECL_DEFAULT___REDARG___CLOSED__0.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedCodeDecl.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCODEDECL_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDLETDECL_DEFAULT___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Compiler.LCNF.instInhabitedCode.default_1._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCODE_DEFAULT__1___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i2_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCODE_DEFAULT__1___REDARG___CLOSED__1.get().clone();
        i2_2 };
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedCode.default_1._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCODE_DEFAULT__1___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lean.Compiler.LCNF.instInhabitedCode.default_1._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCODE_DEFAULT__1___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCODE_DEFAULT__1___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Compiler.LCNF.instInhabitedDeclValue.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLVALUE_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLVALUE_DEFAULT___REDARG___CLOSED__0.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedDeclValue.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLVALUE_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCODE_DEFAULT__1___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Compiler.LCNF.instInhabitedDecl.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECL_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECL_DEFAULT___REDARG___CLOSED__0.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedDecl.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECL_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: u8 = 0u8;
    let x_3: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDDECLVALUE_DEFAULT___CLOSED__0.get().clone();
    let x_4: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGNATURE_DEFAULT___CLOSED__0.get().clone();
    let mut x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_4.clone(), x_3.clone(), x_1.clone()], 1).finish();
    x_5.make_mut().expect("a new constructor").set_u8(0, x_2);
    x_5
});
/// `Lean.Compiler.LCNF.instInhabitedFunDecl.default_1._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDFUNDECL_DEFAULT__1___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDFUNDECL_DEFAULT__1___REDARG___CLOSED__1.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedFunDecl.default_1._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDFUNDECL_DEFAULT__1___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lean.Compiler.LCNF.instInhabitedFunDecl.default_1._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDFUNDECL_DEFAULT__1___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCODE_DEFAULT__1___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDPARAM_DEFAULT___REDARG___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDFUNDECL_DEFAULT__1___REDARG___CLOSED__0.get().clone();
    let x_4: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_4.clone(), x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()],
        0).finish();
    x_5
});
/// `Lean.Compiler.LCNF.instInhabitedLetDecl.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDLETDECL_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDLETDECL_DEFAULT___REDARG___CLOSED__0.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedLetDecl.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDLETDECL_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDLETVALUE_DEFAULT___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDPARAM_DEFAULT___REDARG___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_4: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_3.clone(), x_3.clone(), x_2.clone(), x_1.clone()],
        0).finish();
    x_4
});
/// `Lean.Compiler.LCNF.instInhabitedLetValue.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDLETVALUE_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i2_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDLETVALUE_DEFAULT___REDARG___CLOSED__0.get().clone();
        i2_2 };
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedLetValue.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDLETVALUE_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = G_L_LEAN_COMPILER_LCNF_INSTINHABITEDLITVALUE_DEFAULT.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Compiler.LCNF.instInhabitedParam.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDPARAM_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDPARAM_DEFAULT___REDARG___CLOSED__3.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedParam.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDPARAM_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("_inhabitedExprDummy"));
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedParam.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDPARAM_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDPARAM_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = call_l_lean_name_mkstr1(x_1.clone());
    x_2
});
/// `Lean.Compiler.LCNF.instInhabitedParam.default._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDPARAM_DEFAULT___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDPARAM_DEFAULT___REDARG___CLOSED__1.get().clone();
    let x_3: lean_obj::Obj = call_l_lean_expr_const_override(x_2.clone(), x_1.clone());
    x_3
});
/// `Lean.Compiler.LCNF.instInhabitedParam.default._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDPARAM_DEFAULT___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: u8 = 0u8;
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDPARAM_DEFAULT___REDARG___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let mut x_4: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_3.clone(), x_3.clone(), x_2.clone()], 1).finish();
    x_4.make_mut().expect("a new constructor").set_u8(0, x_1);
    x_4
});
/// `Lean.Compiler.LCNF.instInhabitedSignature.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGNATURE_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGNATURE_DEFAULT___REDARG___CLOSED__1.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Compiler.LCNF.instInhabitedSignature.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGNATURE_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDPARAM_DEFAULT___REDARG___CLOSED__1.get().clone();
    let x_3: lean_obj::Obj = call_l_lean_expr_const_override(x_2.clone(), x_1.clone());
    x_3
});
/// `Lean.Compiler.LCNF.instInhabitedSignature.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGNATURE_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: u8 = 1u8;
    let x_2: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDFUNDECL_DEFAULT__1___REDARG___CLOSED__0.get().clone();
    let x_3: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDSIGNATURE_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_4: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_5: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let mut x_6: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone()],
        1).finish();
    x_6.make_mut().expect("a new constructor").set_u8(0, x_1);
    x_6
});
}

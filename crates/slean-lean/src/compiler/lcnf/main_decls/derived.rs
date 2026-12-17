//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Compiler.LCNF.instBEqPostponedCompileDecls`, from its IR.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.instBEqPostponedCompileDecls",
    module = "Lean.Compiler.LCNF.Main"
)]
pub fn lean_compiler_lcnf_inst_beq_postponed_compile_decls() -> lean_obj::Obj {
    K_L_LEAN_COMPILER_LCNF_INSTBEQPOSTPONEDCOMPILEDECLS.get().clone()
}
/// `Lean.Compiler.LCNF.instBEqPostponedCompileDecls.beq`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.instBEqPostponedCompileDecls.beq",
    boxed,
    types(x0 = "lean_types::lean::compiler::lcnf::main::PostponedCompileDecls", x1 = "lean_types::lean::compiler::lcnf::main::PostponedCompileDecls")
)]
pub fn lean_compiler_lcnf_inst_beq_postponed_compile_decls_beq<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: A1,
        x_2: A2) -> bool {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
    let x_4: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
    let x_5: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
    let x_6: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone();
    let x_7: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_3)).len() as u64));
    let x_8: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_5)).len() as u64));
    let x_9: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_7)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_8)));
    (
        match x_9 as usize { 0 => {  x_9 } 1 => { let x_10: u8 = call_l_array_iseqvaux_at_00lean_compiler_lcnf_instbeqpostponedcompiledecls_beq_spec_0_redarg(
        &x_3, &x_5, x_7.clone()); match x_10 as usize { 0 => {  x_10 } 1 => { let x_11: lean_obj::Obj = x_4.ctor().expect(
        "a constructor").field(0).clone(); let x_12: lean_obj::Obj = x_6.ctor().expect("a constructor").field(0).clone();
        let x_13: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTBEQPOSTPONEDCOMPILEDECLS_BEQ___CLOSED__0.get().clone();
        let x_14: u8 = { let (i1_1, i1_2, i1_3,): (lean_obj::Obj, lean_obj::Obj, lean_obj::Obj,) = (x_13.clone(),
        x_11.clone(), x_12.clone(),); let jp_1 = |i1_4: lean_obj::Obj| { let i1_5: lean_obj::Obj = i1_4.ctor().expect(
        "a constructor").field(0).clone(); match i1_5.unbox().unwrap_or_else(|| usize::from(i1_5.tag().expect(
        "an object"))) { 0 => { let i1_6: u8 = 1u8; i1_6 } 1 => { let i1_7: lean_obj::Obj = i1_5.ctor().expect(
        "a constructor").field(0).clone(); let i1_8: u8 = <lean_types::Boxed<u8> as lean_types::BoxedApi<u8>>::get(
        <lean_types::Boxed<u8> as lean_obj::Value>::cast_ref(&i1_7.clone())); i1_8 } _ => unreachable!(
        "a constructor the case lists") } }; let jp_2 = |i1_9: lean_obj::Obj,
        i1_10: lean_obj::Obj| { let i1_11: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_9)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_10)));
        match i1_11 as usize { 0 => {  i1_11 } 1 => { let i1_12: lean_obj::Obj = K_L_STD_DTREEMAP_INTERNAL_IMPL_FORINSTEP___AT___00STD_DTREEMAP_INTERNAL_IMPL_CONST_BEQ___AT___00STD_DTREEMAP_CONST_BEQ___AT___00STD_TREEMAP_BEQ___AT___00LEAN_COMPILER_LCNF_INSTBEQPOSTPONEDCOMPILEDECLS_BEQ_SPEC__1_SPEC__1_SPEC__2_SPEC__5___REDARG___CLOSED__0.get().clone();
        let i1_13: lean_obj::Obj = call_l_std_dtreemap_internal_impl_forinstep_at_00std_dtreemap_internal_impl_const_beq_at_00std_dtreemap_const_beq_at_00std_treemap_beq_at_00lean_compiler_lcnf_instbeqpostponedcompiledecls_beq_spec_1_spec_1_spec_2_spec_5_redarg(
        &i1_9, &i1_10, i1_1.clone(), i1_3.clone(), i1_12.clone(), i1_2.clone());
        let i1_14: lean_obj::Obj = i1_13.ctor().expect("a constructor").field(0).clone(); jp_1(
        i1_14.clone()) } _ => unreachable!("a constructor the case lists") } };
        let jp_3 = |i1_15: lean_obj::Obj| {  match i1_3.unbox().unwrap_or_else(|| usize::from(i1_3.tag().expect(
        "an object"))) { 0 => { let i1_16: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(0).clone(); jp_2(
        i1_15.clone(), i1_16.clone()) } 1 => { let i1_17: lean_obj::Obj = lean_obj::Obj::boxed(0); jp_2(i1_15.clone(),
        i1_17.clone()) } _ => unreachable!("a constructor the case lists") } }; match i1_2.unbox().unwrap_or_else(
        || usize::from(i1_2.tag().expect("an object"))) { 0 => { let i1_18: lean_obj::Obj = i1_2.ctor().expect(
        "a constructor").field(0).clone(); jp_3(i1_18.clone()) } 1 => { let i1_19: lean_obj::Obj = lean_obj::Obj::boxed(
        0); jp_3(i1_19.clone()) } _ => unreachable!("a constructor the case lists") } }; x_14 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") }) != 0
}
/// `Array.isEqvAux._at_.Lean.Compiler.LCNF.instBEqPostponedCompileDecls.beq.spec_0._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Array.isEqvAux._at_.Lean.Compiler.LCNF.instBEqPostponedCompileDecls.beq.spec_0._redArg",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn array_is_eqv_aux_at_lean_compiler_lcnf_inst_beq_postponed_compile_decls_beq_spec_0_red_arg<A1: lean_obj::Value,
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
        &x_2)).get(i as usize)).expect("an index in bounds").clone(); let x_10: u8 = u8::from(
        lean_types::derive::BEq::beq(<lean_types::init::prelude::Name as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_8)),
        <lean_types::init::prelude::Name as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_9))));
        match x_10 as usize { 0 => {  x_10 } 1 => { let x_11: u8 = call_l_array_iseqvaux_at_00lean_compiler_lcnf_instbeqpostponedcompiledecls_beq_spec_0_redarg(
        x_1, x_2, x_7.clone()); x_11 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
/// `Std.DTreeMap.Internal.Impl.forInStep._at_.Std.DTreeMap.Internal.Impl.Const.beq._at_.Std.DTreeMap.Const.beq._at_.Std.TreeMap.beq._at_.Lean.Compiler.LCNF.instBEqPostponedCompileDecls.beq.spec_1.spec_1.spec_2.spec_5._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Std.DTreeMap.Internal.Impl.forInStep._at_.Std.DTreeMap.Internal.Impl.Const.beq._at_.Std.DTreeMap.Const.beq._at_.Std.TreeMap.beq._at_.Lean.Compiler.LCNF.instBEqPostponedCompileDecls.beq.spec_1.spec_1.spec_2.spec_5._redArg",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj", x2 = "lean_obj::Obj", x3 = "lean_obj::Obj", x4 = "lean_obj::Obj", x5 = "lean_obj::Obj")
)]
pub fn std_dtree_map_internal_impl_for_in_step_at_std_dtree_map_internal_impl_const_beq_at_std_dtree_map_const_beq_at_std_tree_map_beq_at_lean_compiler_lcnf_inst_beq_postponed_compile_decls_beq_spec_1_spec_1_spec_2_spec_5_red_arg<A1: lean_obj::Value,
        A2: lean_obj::Value, A3: lean_obj::Value, A4: lean_obj::Value, A5: lean_obj::Value, A6: lean_obj::Value>(x_1: &A1,
        x_2: &A2, x_3: A3, x_4: A4, x_5: A5, x_6: A6) -> lean_obj::Obj {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(x_4);
    let x_5: lean_obj::Obj = lean_obj::Value::into_obj(x_5);
    let x_6: lean_obj::Obj = lean_obj::Value::into_obj(x_6);
    let x_7: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let jp_1 = |x_8: u8| { let x_9: lean_obj::Obj = lean_obj::Obj::boxed(x_8 as usize);
        let x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_9.clone()], 0).finish();
        let x_11: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_10.clone(), x_7.clone()], 0).finish();
        let x_12: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_11.clone()], 0).finish(); x_12 };
    let x_13: lean_obj::Obj = K_L_STD_DTREEMAP_INTERNAL_IMPL_FORINSTEP___AT___00STD_DTREEMAP_INTERNAL_IMPL_CONST_BEQ___AT___00STD_DTREEMAP_CONST_BEQ___AT___00STD_TREEMAP_BEQ___AT___00LEAN_COMPILER_LCNF_INSTBEQPOSTPONEDCOMPILEDECLS_BEQ_SPEC__1_SPEC__1_SPEC__2_SPEC__5___REDARG___CLOSED__0.get().clone();
    let jp_2 = |x_14: u8| {  match x_6.unbox().unwrap_or_else(|| usize::from(x_6.tag().expect(
        "an object"))) { 0 => { let x_15: lean_obj::Obj = x_6.ctor().expect("a constructor").field(1).clone();
        let x_16: lean_obj::Obj = x_6.ctor().expect("a constructor").field(2).clone();
        let x_17: lean_obj::Obj = x_6.ctor().expect("a constructor").field(3).clone();
        let x_18: lean_obj::Obj = x_6.ctor().expect("a constructor").field(4).clone();
        let x_19: lean_obj::Obj = call_l_std_dtreemap_internal_impl_forinstep_at_00std_dtreemap_internal_impl_const_beq_at_00std_dtreemap_const_beq_at_00std_treemap_beq_at_00lean_compiler_lcnf_instbeqpostponedcompiledecls_beq_spec_1_spec_1_spec_2_spec_5_redarg(
        x_1, x_2, x_3.clone(), x_4.clone(), x_5.clone(), x_17.clone()); match x_19.unbox().unwrap_or_else(|| usize::from(
        x_19.tag().expect("an object"))) { 0 => {  x_19 } 1 => { let jp_3 = |mut x_20: lean_obj::Obj,
        x_21: u8| { let x_22: lean_obj::Obj = { let (i1_1, i1_2, i1_3,): (lean_obj::Obj, lean_obj::Obj,
        lean_obj::Obj,) = (x_3.clone(), x_4.clone(), x_15.clone(),);  match i1_2.unbox().unwrap_or_else(|| usize::from(
        i1_2.tag().expect("an object"))) { 0 => { let i1_4: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(
        1).clone(); let i1_5: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(2).clone();
        let i1_6: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(3).clone();
        let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(4).clone();
        let i1_8: lean_obj::Obj = <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&i1_1.clone()).apply(
        vec![i1_3.clone(), i1_4.clone()]); let i1_9: u8 = <lean_types::Boxed<u8> as lean_types::BoxedApi<u8>>::get(
        <lean_types::Boxed<u8> as lean_obj::Value>::cast_ref(&i1_8.clone()));
        match i1_9 as usize { 0 => { let i1_10: lean_obj::Obj = call_l_std_dtreemap_internal_impl_const_get_x3f_at_00std_dtreemap_internal_impl_const_beq_at_00std_dtreemap_const_beq_at_00std_treemap_beq_at_00lean_compiler_lcnf_instbeqpostponedcompiledecls_beq_spec_1_spec_1_spec_2_spec_3_redarg(
        i1_1.clone(), i1_6.clone(), i1_3.clone()); i1_10 } 1 => { let i1_11: lean_obj::Obj = lean_obj::Obj::new_ctor(1,
        [i1_5.clone()], 0).finish();
        i1_11 } 2 => { let i1_12: lean_obj::Obj = call_l_std_dtreemap_internal_impl_const_get_x3f_at_00std_dtreemap_internal_impl_const_beq_at_00std_dtreemap_const_beq_at_00std_treemap_beq_at_00lean_compiler_lcnf_instbeqpostponedcompiledecls_beq_spec_1_spec_1_spec_2_spec_3_redarg(
        i1_1.clone(), i1_7.clone(), i1_3.clone()); i1_12 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let i1_13: lean_obj::Obj = lean_obj::Obj::boxed(0);
        i1_13 } _ => unreachable!("a constructor the case lists") } };
        let jp_4 = |x_23: lean_obj::Obj| { let x_24: u8 = { let (i1_1, i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (
        x_22.clone(), x_23.clone(),);  match i1_1.unbox().unwrap_or_else(|| usize::from(i1_1.tag().expect(
        "an object"))) { 0 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_3: u8 = 1u8; i1_3 } 1 => { let i1_4: u8 = 0u8; i1_4 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_5: u8 = 0u8; i1_5 } 1 => { let i1_6: lean_obj::Obj = i1_1.ctor().expect(
        "a constructor").field(0).clone(); let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(0).clone();
        let i1_8: u8 = call_l_lean_instbeqdatavalue_beq(&i1_6, &i1_7); i1_8 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
        match x_24 as usize { 0 => {  jp_1(
        x_14) } 1 => {  match x_14 as usize { 0 => { let x_25: lean_obj::Obj = call_l_std_dtreemap_internal_impl_forinstep_at_00std_dtreemap_internal_impl_const_beq_at_00std_dtreemap_const_beq_at_00std_treemap_beq_at_00lean_compiler_lcnf_instbeqpostponedcompiledecls_beq_spec_1_spec_1_spec_2_spec_5_redarg(
        x_1, x_2, x_3.clone(), x_4.clone(), x_13.clone(), x_18.clone()); x_25 } 1 => {  jp_1(x_14) } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
        match x_21 as usize { 0 => { x_20.make_mut().expect("a constructor").set(0, x_16.clone()); jp_4(
        x_20.clone()) } 1 => { let x_26: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_16.clone()], 0).finish(); jp_4(
        x_26.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_27: u8 = u8::from(
        !x_19.is_exclusive()); match x_27 as usize { 0 => { let _x_28: lean_obj::Obj = x_19.ctor().expect(
        "a constructor").field(0).clone(); jp_3(x_19.clone(), x_27) } 1 => {  jp_3(lean_obj::Obj::boxed(0),
        x_27) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_29: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_5.clone()],
        0).finish(); x_29 } _ => unreachable!("a constructor the case lists") } };
    let x_30: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
    match x_30 as usize { 0 => { let x_31: u8 = 1u8; jp_2(x_31) } 1 => { let x_32: u8 = 0u8; jp_2(
        x_32) } _ => unreachable!("a constructor the case lists") }
}
/// `Std.DTreeMap.Internal.Impl.Const.get?._at_.Std.DTreeMap.Internal.Impl.Const.beq._at_.Std.DTreeMap.Const.beq._at_.Std.TreeMap.beq._at_.Lean.Compiler.LCNF.instBEqPostponedCompileDecls.beq.spec_1.spec_1.spec_2.spec_3._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Std.DTreeMap.Internal.Impl.Const.get?._at_.Std.DTreeMap.Internal.Impl.Const.beq._at_.Std.DTreeMap.Const.beq._at_.Std.TreeMap.beq._at_.Lean.Compiler.LCNF.instBEqPostponedCompileDecls.beq.spec_1.spec_1.spec_2.spec_3._redArg",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn std_dtree_map_internal_impl_const_get_at_std_dtree_map_internal_impl_const_beq_at_std_dtree_map_const_beq_at_std_tree_map_beq_at_lean_compiler_lcnf_inst_beq_postponed_compile_decls_beq_spec_1_spec_1_spec_2_spec_3_red_arg<A1: lean_obj::Value,
        A2: lean_obj::Value, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 0 => { let x_4: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone();
        let x_5: lean_obj::Obj = x_2.ctor().expect("a constructor").field(2).clone();
        let x_6: lean_obj::Obj = x_2.ctor().expect("a constructor").field(3).clone();
        let x_7: lean_obj::Obj = x_2.ctor().expect("a constructor").field(4).clone();
        let x_8: lean_obj::Obj = <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&x_1.clone()).apply(
        vec![x_3.clone(), x_4.clone()]); let x_9: u8 = <lean_types::Boxed<u8> as lean_types::BoxedApi<u8>>::get(
        <lean_types::Boxed<u8> as lean_obj::Value>::cast_ref(&x_8.clone()));
        match x_9 as usize { 0 => { let x_10: lean_obj::Obj = { let (i1_1, i1_2, i1_3,): (lean_obj::Obj, lean_obj::Obj,
        lean_obj::Obj,) = (x_1.clone(), x_6.clone(), x_3.clone(),);  match i1_2.unbox().unwrap_or_else(|| usize::from(
        i1_2.tag().expect("an object"))) { 0 => { let i1_4: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(
        1).clone(); let i1_5: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(2).clone();
        let i1_6: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(3).clone();
        let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(4).clone();
        let i1_8: lean_obj::Obj = <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&i1_1.clone()).apply(
        vec![i1_3.clone(), i1_4.clone()]); let i1_9: u8 = <lean_types::Boxed<u8> as lean_types::BoxedApi<u8>>::get(
        <lean_types::Boxed<u8> as lean_obj::Value>::cast_ref(&i1_8.clone()));
        match i1_9 as usize { 0 => { let i1_10: lean_obj::Obj = call_l_std_dtreemap_internal_impl_const_get_x3f_at_00std_dtreemap_internal_impl_const_beq_at_00std_dtreemap_const_beq_at_00std_treemap_beq_at_00lean_compiler_lcnf_instbeqpostponedcompiledecls_beq_spec_1_spec_1_spec_2_spec_3_redarg(
        i1_1.clone(), i1_6.clone(), i1_3.clone()); i1_10 } 1 => { let i1_11: lean_obj::Obj = lean_obj::Obj::new_ctor(1,
        [i1_5.clone()], 0).finish();
        i1_11 } 2 => { let i1_12: lean_obj::Obj = call_l_std_dtreemap_internal_impl_const_get_x3f_at_00std_dtreemap_internal_impl_const_beq_at_00std_dtreemap_const_beq_at_00std_treemap_beq_at_00lean_compiler_lcnf_instbeqpostponedcompiledecls_beq_spec_1_spec_1_spec_2_spec_3_redarg(
        i1_1.clone(), i1_7.clone(), i1_3.clone()); i1_12 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let i1_13: lean_obj::Obj = lean_obj::Obj::boxed(0);
        i1_13 } _ => unreachable!("a constructor the case lists") } };
        x_10 } 1 => { let x_11: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_5.clone()], 0).finish();
        x_11 } 2 => { let x_12: lean_obj::Obj = { let (i1_1, i1_2, i1_3,): (lean_obj::Obj, lean_obj::Obj,
        lean_obj::Obj,) = (x_1.clone(), x_7.clone(), x_3.clone(),);  match i1_2.unbox().unwrap_or_else(|| usize::from(
        i1_2.tag().expect("an object"))) { 0 => { let i1_4: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(
        1).clone(); let i1_5: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(2).clone();
        let i1_6: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(3).clone();
        let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(4).clone();
        let i1_8: lean_obj::Obj = <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&i1_1.clone()).apply(
        vec![i1_3.clone(), i1_4.clone()]); let i1_9: u8 = <lean_types::Boxed<u8> as lean_types::BoxedApi<u8>>::get(
        <lean_types::Boxed<u8> as lean_obj::Value>::cast_ref(&i1_8.clone()));
        match i1_9 as usize { 0 => { let i1_10: lean_obj::Obj = call_l_std_dtreemap_internal_impl_const_get_x3f_at_00std_dtreemap_internal_impl_const_beq_at_00std_dtreemap_const_beq_at_00std_treemap_beq_at_00lean_compiler_lcnf_instbeqpostponedcompiledecls_beq_spec_1_spec_1_spec_2_spec_3_redarg(
        i1_1.clone(), i1_6.clone(), i1_3.clone()); i1_10 } 1 => { let i1_11: lean_obj::Obj = lean_obj::Obj::new_ctor(1,
        [i1_5.clone()], 0).finish();
        i1_11 } 2 => { let i1_12: lean_obj::Obj = call_l_std_dtreemap_internal_impl_const_get_x3f_at_00std_dtreemap_internal_impl_const_beq_at_00std_dtreemap_const_beq_at_00std_treemap_beq_at_00lean_compiler_lcnf_instbeqpostponedcompiledecls_beq_spec_1_spec_1_spec_2_spec_3_redarg(
        i1_1.clone(), i1_7.clone(), i1_3.clone()); i1_12 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let i1_13: lean_obj::Obj = lean_obj::Obj::boxed(0);
        i1_13 } _ => unreachable!("a constructor the case lists") } }; x_12 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_13: lean_obj::Obj = lean_obj::Obj::boxed(0);
        x_13 } _ => unreachable!("a constructor the case lists") }
}
}
lean_obj::import! {
    fn call_l_array_iseqvaux_at_00lean_compiler_lcnf_instbeqpostponedcompiledecls_beq_spec_0_redarg(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj,
        a2: lean_obj::Obj) -> u8 = "l_Array_isEqvAux___at___00Lean_Compiler_LCNF_instBEqPostponedCompileDecls_beq_spec__0___redArg";
    fn call_l_lean_instbeqdatavalue_beq(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> u8 = "l_Lean_instBEqDataValue_beq";
    fn call_l_std_dtreemap_internal_impl_const_get_x3f_at_00std_dtreemap_internal_impl_const_beq_at_00std_dtreemap_const_beq_at_00std_treemap_beq_at_00lean_compiler_lcnf_instbeqpostponedcompiledecls_beq_spec_1_spec_1_spec_2_spec_3_redarg(
        a0: lean_obj::Obj, a1: lean_obj::Obj,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Std_DTreeMap_Internal_Impl_Const_beq___at___00Std_DTreeMap_Const_beq___at___00Std_TreeMap_beq___at___00Lean_Compiler_LCNF_instBEqPostponedCompileDecls_beq_spec__1_spec__1_spec__2_spec__3___redArg";
    fn call_l_std_dtreemap_internal_impl_forinstep_at_00std_dtreemap_internal_impl_const_beq_at_00std_dtreemap_const_beq_at_00std_treemap_beq_at_00lean_compiler_lcnf_instbeqpostponedcompiledecls_beq_spec_1_spec_1_spec_2_spec_5_redarg(
        a0: &lean_obj::Obj, a1: &lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj,
        a5: lean_obj::Obj) -> lean_obj::Obj = "l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_Const_beq___at___00Std_DTreeMap_Const_beq___at___00Std_TreeMap_beq___at___00Lean_Compiler_LCNF_instBEqPostponedCompileDecls_beq_spec__1_spec__1_spec__2_spec__5___redArg";
    pap fn pap_l_lean_compiler_lcnf_instbeqpostponedcompiledecls_beq_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instBEqPostponedCompileDecls_beq___boxed" / 2;
    pap fn pap_l_private_lean_data_name_0_lean_name_quickcmpimpl_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed" / 2;
}
lean_types::lean_items! {
/// `Lean.Compiler.LCNF.instBEqPostponedCompileDecls`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTBEQPOSTPONEDCOMPILEDECLS: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTBEQPOSTPONEDCOMPILEDECLS___CLOSED__0.get().clone();
    x_1
});
/// `Lean.Compiler.LCNF.instBEqPostponedCompileDecls.beq._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTBEQPOSTPONEDCOMPILEDECLS_BEQ___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_private_lean_data_name_0_lean_name_quickcmpimpl_boxed_0());
    x_1
});
/// `Lean.Compiler.LCNF.instBEqPostponedCompileDecls._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTBEQPOSTPONEDCOMPILEDECLS___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_compiler_lcnf_instbeqpostponedcompiledecls_beq_boxed_0());
    x_1
});
/// `Std.DTreeMap.Internal.Impl.forInStep._at_.Std.DTreeMap.Internal.Impl.Const.beq._at_.Std.DTreeMap.Const.beq._at_.Std.TreeMap.beq._at_.Lean.Compiler.LCNF.instBEqPostponedCompileDecls.beq.spec_1.spec_1.spec_2.spec_5._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_STD_DTREEMAP_INTERNAL_IMPL_FORINSTEP___AT___00STD_DTREEMAP_INTERNAL_IMPL_CONST_BEQ___AT___00STD_DTREEMAP_CONST_BEQ___AT___00STD_TREEMAP_BEQ___AT___00LEAN_COMPILER_LCNF_INSTBEQPOSTPONEDCOMPILEDECLS_BEQ_SPEC__1_SPEC__1_SPEC__2_SPEC__5___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
}

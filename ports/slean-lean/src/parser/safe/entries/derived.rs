//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Parser.instDecidableEqRecoveryContext`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Parser.instDecidableEqRecoveryContext",
    boxed,
    types(x0 = "&lean_types::lean::parser::basic::RecoveryContext", x1 = "&lean_types::lean::parser::basic::RecoveryContext")
)]
pub fn lean_parser_inst_decidable_eq_recovery_context<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1,
        x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: u8 = call_l_lean_parser_instdecidableeqrecoverycontext_deceq(x_1, x_2);
    (x_3) != 0
}
/// `Lean.Parser.instDecidableEqRecoveryContext.decEq`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Parser.instDecidableEqRecoveryContext.decEq",
    boxed,
    types(x0 = "&lean_types::lean::parser::basic::RecoveryContext", x1 = "&lean_types::lean::parser::basic::RecoveryContext")
)]
pub fn lean_parser_inst_decidable_eq_recovery_context_dec_eq<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1,
        x_2: &A2) -> bool {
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
}
lean_obj::import! {
    fn call_l_lean_parser_instdecidableeqrecoverycontext_deceq(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj) -> u8 = "l_Lean_Parser_instDecidableEqRecoveryContext_decEq";
}

lean_types::lean_items! {
/// `Lean.Parser.instInhabitedParserInfo.default._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.Parser.instInhabitedParserInfo.default._lam_0", boxed)]
pub fn lean_parser_inst_inhabited_parser_info_default_lam_0(x_1: &lean_obj::Obj) -> lean_obj::Obj {
    x_1.clone()
}
/// `Lean.Parser.instInhabitedParserInfo.default._lam_1`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.Parser.instInhabitedParserInfo.default._lam_1", boxed)]
pub fn lean_parser_inst_inhabited_parser_info_default_lam_1(x_1: &lean_obj::Obj) -> lean_obj::Obj {
    x_1.clone()
}
/// `Lean.Parser.instBEqParserCacheKey`, from its IR.
#[lean_obj::lean_export("Lean.Parser.instBEqParserCacheKey", module = "Lean.Parser.Types")]
pub fn lean_parser_inst_beq_parser_cache_key() -> lean_obj::Obj {
    K_L_LEAN_PARSER_INSTBEQPARSERCACHEKEY.get().clone()
}
/// `Lean.Parser.instBEqParserCacheKey.beq`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Parser.instBEqParserCacheKey.beq",
    boxed,
    slot,
    types(x0 = "&lean_types::lean::parser::types::ParserCacheKey", x1 = "&lean_types::lean::parser::types::ParserCacheKey")
)]
pub fn lean_parser_inst_beq_parser_cache_key_beq<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1, x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
    let x_4: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
    let x_5: lean_obj::Obj = x_1.ctor().expect("a constructor").field(2).clone();
    let x_6: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
    let x_7: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone();
    let x_8: lean_obj::Obj = x_2.ctor().expect("a constructor").field(2).clone();
    let jp_1 = || { let x_9: u8 = u8::from(lean_types::derive::BEq::beq(
        <lean_types::init::prelude::Name as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_4)), <lean_types::init::prelude::Name as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7))));
        match x_9 as usize { 0 => {  x_9 } 1 => { let x_10: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_5)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_8))); x_10 } _ => unreachable!(
        "a constructor the case lists") } };
    let x_11: lean_obj::Obj = x_3.ctor().expect("a constructor").field(0).clone();
    let x_12: lean_obj::Obj = x_3.ctor().expect("a constructor").field(1).clone();
    let x_13: u8 = { let c = x_3.ctor().expect("a constructor"); c.u8(8 * (4 - c.num_objs()) + 0) };
    let x_14: lean_obj::Obj = x_3.ctor().expect("a constructor").field(2).clone();
    let x_15: lean_obj::Obj = x_3.ctor().expect("a constructor").field(3).clone();
    let x_16: lean_obj::Obj = x_6.ctor().expect("a constructor").field(0).clone();
    let x_17: lean_obj::Obj = x_6.ctor().expect("a constructor").field(1).clone();
    let x_18: u8 = { let c = x_6.ctor().expect("a constructor"); c.u8(8 * (4 - c.num_objs()) + 0) };
    let x_19: lean_obj::Obj = x_6.ctor().expect("a constructor").field(2).clone();
    let x_20: lean_obj::Obj = x_6.ctor().expect("a constructor").field(3).clone();
    let jp_2 = || { let x_21: u8 = { let (i1_1, i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (x_14.clone(), x_19.clone(),);
         match i1_1.unbox().unwrap_or_else(|| usize::from(i1_1.tag().expect(
        "an object"))) { 0 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_3: u8 = 1u8; i1_3 } 1 => { let i1_4: u8 = 0u8; i1_4 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_5: u8 = 0u8; i1_5 } 1 => { let i1_6: lean_obj::Obj = i1_1.ctor().expect(
        "a constructor").field(0).clone(); let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(0).clone();
        let i1_8: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_6)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_7)));
        i1_8 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } };
        match x_21 as usize { 0 => {  x_21 } 1 => { let x_22: usize = std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_15).addr(); let x_23: usize = std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_20).addr();
        let x_24: u8 = u8::from(x_22 == x_23);
        match x_24 as usize { 0 => { let x_25: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_15)).len() as u64)); let x_26: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_20)).len() as u64)); let x_27: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_25)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_26)));
        match x_27 as usize { 0 => {  x_27 } 1 => { let x_28: u8 = call_l_array_iseqvaux_at_00lean_parser_instbeqparsercachekey_beq_spec_1_redarg(
        &x_15, &x_20, x_25.clone()); match x_28 as usize { 0 => {  x_28 } 1 => {  jp_1() } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  jp_1() } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
    let x_29: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_11)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_16)));
    (match x_29 as usize { 0 => {  x_29 } 1 => { let x_30: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_12)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_17)));
        match x_30 as usize { 0 => {  x_30 } 1 => {  match x_18 as usize { 0 => {  match x_13 as usize { 0 => {  jp_2() } 1 => {  x_18 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  match x_13 as usize { 0 => {  x_13 } 1 => {  jp_2() } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") }) != 0
}
/// `Array.isEqvAux._at_.Lean.Parser.instBEqParserCacheKey.beq.spec_1._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Array.isEqvAux._at_.Lean.Parser.instBEqParserCacheKey.beq.spec_1._redArg",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn array_is_eqv_aux_at_lean_parser_inst_beq_parser_cache_key_beq_spec_1_red_arg<A1: lean_obj::Value,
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
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_8)).as_str() == <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_9)).as_str());
        match x_10 as usize { 0 => {  x_10 } 1 => { let x_11: u8 = call_l_array_iseqvaux_at_00lean_parser_instbeqparsercachekey_beq_spec_1_redarg(
        x_1, x_2, x_7.clone()); x_11 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
}
lean_obj::import! {
    fn call_l_array_iseqvaux_at_00lean_parser_instbeqparsercachekey_beq_spec_1_redarg(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj,
        a2: lean_obj::Obj) -> u8 = "l_Array_isEqvAux___at___00Lean_Parser_instBEqParserCacheKey_beq_spec__1___redArg";
    pap fn pap_l_lean_parser_instbeqparsercachekey_beq_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Parser_instBEqParserCacheKey_beq___boxed" / 2;
}
lean_types::lean_items! {
/// `Lean.Parser.instBEqParserCacheKey`, a closed term the lambdas read, built once.
static K_L_LEAN_PARSER_INSTBEQPARSERCACHEKEY: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LEAN_PARSER_INSTBEQPARSERCACHEKEY___CLOSED__0.get().clone();
    x_1
});
/// `Lean.Parser.instBEqParserCacheKey._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_PARSER_INSTBEQPARSERCACHEKEY___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_parser_instbeqparsercachekey_beq_boxed_0());
    x_1
});
}

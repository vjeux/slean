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
    // v4.33.1: the contexts by `instBEqCacheableParserContext.beq`, then the parser's name and the
    // position.
    use lean_types::lean::parser::types::ParserCacheKey;
    super::inst_b_eq_parser_cache_key_beq(
        <ParserCacheKey as lean_obj::Value>::cast_ref(lean_obj::Value::as_obj(x_1)),
        <ParserCacheKey as lean_obj::Value>::cast_ref(lean_obj::Value::as_obj(x_2)),
    )
}
}
lean_obj::import! {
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

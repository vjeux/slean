//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Compiler.LCNF.instInhabitedCacheExtension`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedCacheExtension", erased = [0, 1], boxed, red_arg(void), red_arg_boxed, types(x2 = "&lean_types::init::prelude::BEq<lean_obj::Obj>", x3 = "&lean_types::init::prelude::Hashable<lean_obj::Obj>"))]
pub fn lean_compiler_lcnf_inst_inhabited_cache_extension<A3: lean_obj::Value, A4: lean_obj::Value>(_x_3: &A3,
        _x_4: &A4) -> lean_obj::Obj {
    let x_5: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCACHEEXTENSION_DEFAULT___REDARG___CLOSED__0.get().clone();
    x_5
}
/// `Lean.Compiler.LCNF.instInhabitedCacheExtension.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instInhabitedCacheExtension.default", erased = [0, 1], boxed, red_arg(void), red_arg_boxed, types(x2 = "&lean_types::init::prelude::BEq<lean_obj::Obj>", x3 = "&lean_types::init::prelude::Hashable<lean_obj::Obj>"))]
pub fn lean_compiler_lcnf_inst_inhabited_cache_extension_default<A3: lean_obj::Value, A4: lean_obj::Value>(_x_3: &A3,
        _x_4: &A4) -> lean_obj::Obj {
    let x_5: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCACHEEXTENSION_DEFAULT___REDARG___CLOSED__0.get().clone();
    x_5
}
/// `Lean.Compiler.LCNF.instDecidableEqPhase`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instDecidableEqPhase", boxed, repr(x0 = u8, x1 = u8), types(x0 = "lean_types::lean::compiler::lcnf::compiler_m::Phase", x1 = "lean_types::lean::compiler::lcnf::compiler_m::Phase"))]
pub fn lean_compiler_lcnf_inst_decidable_eq_phase<A1: lean_types::BoxedScalar, A2: lean_types::BoxedScalar>(x_1: A1,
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
}
lean_obj::import! {
    pap fn pap_l_lean_instinhabitedenvextension_default_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedEnvExtension_default___redArg___lam__0___boxed" / 1;
}
lean_types::lean_items! {
/// `Lean.Compiler.LCNF.instInhabitedCacheExtension.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTINHABITEDCACHEEXTENSION_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDENVEXTENSION_DEFAULT___REDARG___CLOSED__1.get().clone();
        i1_2 };
    x_1
});
/// `Lean.instInhabitedEnvExtension.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDENVEXTENSION_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_instinhabitedenvextension_default_redarg_lam_0_boxed_0());
    x_1
});
/// `Lean.instInhabitedEnvExtension.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDENVEXTENSION_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: u8 = 0u8;
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_4: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_5: lean_obj::Obj = K_L_LEAN_INSTINHABITEDENVEXTENSION_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_6: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let mut x_7: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_6.clone(), x_5.clone(), x_4.clone(), x_3.clone(),
        x_2.clone(), x_3.clone()], 1).finish();
    x_7.make_mut().expect("a new constructor").set_u8(0, x_1);
    x_7
});
}

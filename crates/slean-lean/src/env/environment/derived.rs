//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.instInhabitedEnvExtension`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedEnvExtension", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_inst_inhabited_env_extension() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDENVEXTENSION_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.instInhabitedEnvExtension.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedEnvExtension.default", erased = [0])]
pub fn lean_inst_inhabited_env_extension_default() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDENVEXTENSION_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.instInhabitedEnvExtension.default._redArg._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedEnvExtension.default._redArg._lam_0", world, boxed)]
pub fn lean_inst_inhabited_env_extension_default_red_arg_lam_0() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDENVEXTENSION_DEFAULT___REDARG___LAM__0___CLOSED__1.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_2.clone()], 0).finish();
    x_3
}
/// `Lean.instInhabitedOLeanEntries`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedOLeanEntries", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_inst_inhabited_olean_entries<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_2.clone(), x_2.clone()], 0).finish();
    x_3
}
/// `Lean.instInhabitedOLeanEntries.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedOLeanEntries.default", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_inst_inhabited_olean_entries_default<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_2.clone(), x_2.clone()], 0).finish();
    x_3
}
/// `Lean.instInhabitedVisibilityMap.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedVisibilityMap.default", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_inst_inhabited_visibility_map_default<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_2.clone()], 0).finish();
    x_3
}
/// `_private.Lean.Environment.0.Lean.instInhabitedVisibilityMap`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("_private.Lean.Environment.0.Lean.instInhabitedVisibilityMap", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn _private_lean_environment_0_lean_inst_inhabited_visibility_map<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_2.clone()], 0).finish();
    x_3
}
/// `Lean.OLeanLevel.ofNat`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.OLeanLevel.ofNat", boxed, ret_repr = u8, types(x0 = "&lean_obj::Nat"))]
pub fn lean_olean_level_of_nat<A1: lean_obj::Value>(x_1: &A1) -> u8 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
    match x_3 as usize { 0 => { let x_4: lean_obj::Obj = lean_obj::Obj::boxed(1); let x_5: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4)));
        match x_5 as usize { 0 => { let x_6: u8 = 2u8; x_6 } 1 => { let x_7: u8 = 1u8; x_7 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_8: u8 = 0u8; x_8 } _ => unreachable!(
        "a constructor the case lists") }
}
/// `Lean.instDecidableEqOLeanLevel`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instDecidableEqOLeanLevel", boxed, repr(x0 = u8, x1 = u8), types(x0 = "lean_types::lean::environment::OLeanLevel", x1 = "lean_types::lean::environment::OLeanLevel"))]
pub fn lean_inst_decidable_eq_olean_level<A1: lean_types::BoxedScalar, A2: lean_types::BoxedScalar>(x_1: A1,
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
/// `Lean.instInhabitedEnvExtension.default._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedEnvExtension.default._redArg", world, boxed)]
pub fn lean_inst_inhabited_env_extension_default_red_arg() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDENVEXTENSION_DEFAULT___REDARG___CLOSED__1.get().clone();
    x_2
}
}
lean_obj::import! {
    pap fn pap_l_lean_instinhabitedenvextension_default_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_instInhabitedEnvExtension_default___redArg___lam__0___boxed" / 1;
}
lean_types::lean_items! {
/// `Lean.instInhabitedEnvExtension.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDENVEXTENSION_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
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
/// `Lean.instInhabitedEnvExtension.default._redArg._lam_0._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDENVEXTENSION_DEFAULT___REDARG___LAM__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("(`Inhabited.default` for `IO.Error`)"));
    x_1
});
/// `Lean.instInhabitedEnvExtension.default._redArg._lam_0._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDENVEXTENSION_DEFAULT___REDARG___LAM__0___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_INSTINHABITEDENVEXTENSION_DEFAULT___REDARG___LAM__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(18, [x_1.clone()], 0).finish();
    x_2
});
}

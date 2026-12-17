//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Meta.instInhabitedKExprMap`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.instInhabitedKExprMap", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_meta_inst_inhabited_kexpr_map() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_META_INSTINHABITEDKEXPRMAP_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Meta.instInhabitedKExprMap.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.instInhabitedKExprMap.default", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_meta_inst_inhabited_kexpr_map_default() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_META_INSTINHABITEDKEXPRMAP_DEFAULT___CLOSED__0.get().clone();
    x_2
}
}
lean_types::lean_items! {
/// `Lean.Meta.instInhabitedKExprMap.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTINHABITEDKEXPRMAP_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_META_INSTINHABITEDKEXPRMAP_DEFAULT___REDARG___CLOSED__1.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Meta.instInhabitedKExprMap.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTINHABITEDKEXPRMAP_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i2_2: lean_obj::Obj = K_L_LEAN_PERSISTENTHASHMAP_MKEMPTYENTRIESARRAY___REDARG___CLOSED__0.get().clone();
        i2_2 };
    x_1
});
/// `Lean.Meta.instInhabitedKExprMap.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_META_INSTINHABITEDKEXPRMAP_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_META_INSTINHABITEDKEXPRMAP_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.PersistentHashMap.mkEmptyEntriesArray._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_PERSISTENTHASHMAP_MKEMPTYENTRIESARRAY___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(2);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(32);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::replicate(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(&x_2.clone()).to_u64().expect("a small size") as usize,
        x_1.clone()));
    x_3
});
}

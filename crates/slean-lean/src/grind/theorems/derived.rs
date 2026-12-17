//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Meta.Grind.instInhabitedTheorems`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.Grind.instInhabitedTheorems", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_meta_grind_inst_inhabited_theorems() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_META_GRIND_INSTINHABITEDTHEOREMS_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Meta.Grind.instInhabitedTheorems.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.Grind.instInhabitedTheorems.default", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_meta_grind_inst_inhabited_theorems_default() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_META_GRIND_INSTINHABITEDTHEOREMS_DEFAULT___CLOSED__0.get().clone();
    x_2
}
}
lean_types::lean_items! {
/// `Lean.Meta.Grind.instInhabitedTheorems.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_GRIND_INSTINHABITEDTHEOREMS_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_META_GRIND_INSTINHABITEDTHEOREMS_DEFAULT___REDARG___CLOSED__1.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Meta.Grind.instInhabitedTheorems.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_GRIND_INSTINHABITEDTHEOREMS_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_PERSISTENTHASHMAP_EMPTY___AT___00LEAN_META_GRIND_INSTINHABITEDTHEOREMS_DEFAULT_SPEC__0___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Meta.Grind.instInhabitedTheorems.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_META_GRIND_INSTINHABITEDTHEOREMS_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_PERSISTENTHASHMAP_EMPTY___AT___00LEAN_META_GRIND_INSTINHABITEDTHEOREMS_DEFAULT_SPEC__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_META_GRIND_INSTINHABITEDTHEOREMS_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone(), x_1.clone(), x_2.clone()],
        0).finish();
    x_3
});
/// `Lean.PersistentHashMap.empty._at_.Lean.Meta.Grind.instInhabitedTheorems.default.spec_0._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_PERSISTENTHASHMAP_EMPTY___AT___00LEAN_META_GRIND_INSTINHABITEDTHEOREMS_DEFAULT_SPEC__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i2_2: lean_obj::Obj = K_L_LEAN_PERSISTENTHASHMAP_EMPTY___AT___00LEAN_META_GRIND_INSTINHABITEDTHEOREMS_DEFAULT_SPEC__0___REDARG___CLOSED__1.get().clone();
        i2_2 };
    x_1
});
/// `Lean.PersistentHashMap.empty._at_.Lean.Meta.Grind.instInhabitedTheorems.default.spec_0._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_PERSISTENTHASHMAP_EMPTY___AT___00LEAN_META_GRIND_INSTINHABITEDTHEOREMS_DEFAULT_SPEC__0___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i3_2: lean_obj::Obj = K_L_LEAN_PERSISTENTHASHMAP_MKEMPTYENTRIESARRAY___REDARG___CLOSED__0.get().clone();
        i3_2 };
    x_1
});
/// `Lean.PersistentHashMap.empty._at_.Lean.Meta.Grind.instInhabitedTheorems.default.spec_0._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_PERSISTENTHASHMAP_EMPTY___AT___00LEAN_META_GRIND_INSTINHABITEDTHEOREMS_DEFAULT_SPEC__0___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_PERSISTENTHASHMAP_EMPTY___AT___00LEAN_META_GRIND_INSTINHABITEDTHEOREMS_DEFAULT_SPEC__0___REDARG___CLOSED__0.get().clone();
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

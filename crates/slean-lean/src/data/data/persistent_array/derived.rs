//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.instInhabitedPersistentArray`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedPersistentArray", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_inst_inhabited_persistent_array() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPERSISTENTARRAY_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.instInhabitedPersistentArray.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedPersistentArray.default", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_inst_inhabited_persistent_array_default() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPERSISTENTARRAY_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.instInhabitedPersistentArrayNode`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedPersistentArrayNode", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_inst_inhabited_persistent_array_node() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPERSISTENTARRAYNODE_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.instInhabitedPersistentArrayNode.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedPersistentArrayNode.default", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_inst_inhabited_persistent_array_node_default() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPERSISTENTARRAYNODE_DEFAULT___CLOSED__0.get().clone();
    x_2
}
}
lean_types::lean_items! {
/// `Lean.instInhabitedPersistentArrayNode.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDPERSISTENTARRAYNODE_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPERSISTENTARRAYNODE_DEFAULT___REDARG___CLOSED__1.get().clone();
        i1_2 };
    x_1
});
/// `Lean.instInhabitedPersistentArrayNode.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDPERSISTENTARRAYNODE_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lean.instInhabitedPersistentArrayNode.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDPERSISTENTARRAYNODE_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPERSISTENTARRAYNODE_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.instInhabitedPersistentArray.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDPERSISTENTARRAY_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPERSISTENTARRAY_DEFAULT___REDARG___CLOSED__1.get().clone();
        i1_2 };
    x_1
});
/// `Lean.instInhabitedPersistentArray.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDPERSISTENTARRAY_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(32);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone()], 0).finish();
    x_3
});
/// `Lean.instInhabitedPersistentArray.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDPERSISTENTARRAY_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: usize = 5usize;
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let _x_3: lean_obj::Obj = lean_obj::Obj::boxed(32);
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    let x_5: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPERSISTENTARRAY_DEFAULT___REDARG___CLOSED__0.get().clone();
    let mut x_6: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_5.clone(), x_4.clone(), x_2.clone(), x_2.clone()],
        8).finish();
    x_6.make_mut().expect("a new constructor").set_usize(0, x_1);
    x_6
});
}

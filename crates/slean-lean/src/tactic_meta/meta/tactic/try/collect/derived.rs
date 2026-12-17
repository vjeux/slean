//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Meta.Try.Collector.instInhabitedOrdSet`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.Try.Collector.instInhabitedOrdSet", erased = [0], boxed, red_arg(void), red_arg_boxed, types(x1 = "&lean_types::init::prelude::Hashable<lean_obj::Obj>", x2 = "&lean_types::init::prelude::BEq<lean_obj::Obj>"))]
pub fn lean_meta_try_collector_inst_inhabited_ord_set<A2: lean_obj::Value, A3: lean_obj::Value>(_x_2: &A2,
        _x_3: &A3) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LEAN_META_TRY_COLLECTOR_INSTINHABITEDORDSET_DEFAULT___CLOSED__0.get().clone();
    x_4
}
/// `Lean.Meta.Try.Collector.instInhabitedOrdSet.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.Try.Collector.instInhabitedOrdSet.default", erased = [0], boxed, red_arg(void), red_arg_boxed, types(x1 = "&lean_types::init::prelude::Hashable<lean_obj::Obj>", x2 = "&lean_types::init::prelude::BEq<lean_obj::Obj>"))]
pub fn lean_meta_try_collector_inst_inhabited_ord_set_default<A2: lean_obj::Value, A3: lean_obj::Value>(_x_2: &A2,
        _x_3: &A3) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LEAN_META_TRY_COLLECTOR_INSTINHABITEDORDSET_DEFAULT___CLOSED__0.get().clone();
    x_4
}
}
lean_types::lean_items! {
/// `Lean.Meta.Try.Collector.instInhabitedOrdSet.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_TRY_COLLECTOR_INSTINHABITEDORDSET_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_META_TRY_COLLECTOR_INSTINHABITEDORDSET_DEFAULT___REDARG___CLOSED__3.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Meta.Try.Collector.instInhabitedOrdSet.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_TRY_COLLECTOR_INSTINHABITEDORDSET_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lean.Meta.Try.Collector.instInhabitedOrdSet.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_META_TRY_COLLECTOR_INSTINHABITEDORDSET_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(16);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::replicate(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(&x_2.clone()).to_u64().expect("a small size") as usize,
        x_1.clone()));
    x_3
});
/// `Lean.Meta.Try.Collector.instInhabitedOrdSet.default._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_META_TRY_COLLECTOR_INSTINHABITEDORDSET_DEFAULT___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_META_TRY_COLLECTOR_INSTINHABITEDORDSET_DEFAULT___REDARG___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Meta.Try.Collector.instInhabitedOrdSet.default._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_META_TRY_COLLECTOR_INSTINHABITEDORDSET_DEFAULT___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_META_TRY_COLLECTOR_INSTINHABITEDORDSET_DEFAULT___REDARG___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_META_TRY_COLLECTOR_INSTINHABITEDORDSET_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
}

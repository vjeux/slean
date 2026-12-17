//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};
#[allow(unused_imports)]
use slean_lean::data::derive_rt::{Rt, except};

lean_types::lean_items! {
/// `Lake.instReprModuleFacet`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lake.instReprModuleFacet", erased = [0], red_arg(x1), types(x1 = "lean_types::init::data::repr::Repr<lean_obj::Obj>"))]
pub fn lake_inst_repr_module_facet<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lake_instreprmodulefacet_repr_boxed_2(lean_obj::Obj::boxed(
        0), x_2.clone()));
    x_3
}
/// `Lake.instReprModuleFacet.repr`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lake.instReprModuleFacet.repr", erased = [0], boxed, red_arg(x2), types(x1 = "&lean_types::init::data::repr::Repr<lean_obj::Obj>", x2 = "lean_obj::Obj", x3 = "&lean_obj::Nat"))]
pub fn lake_inst_repr_module_facet_repr<A2: lean_obj::Value, A3: lean_obj::Value, A4: lean_obj::Value>(_x_2: &A2, x_3: A3,
        _x_4: &A4) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_5: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_3.clone(),);
        let i1_2: lean_obj::Obj = K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__5.get().clone();
        let i1_3: lean_obj::Obj = K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__6.get().clone();
        let i1_4: lean_obj::Obj = K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__7.get().clone();
        let i1_5: lean_obj::Obj = lean_obj::Obj::boxed(0); let i1_6: lean_obj::Obj = call_l_lean_name_reprprec(
        i1_1.clone(), &i1_5); let i1_7: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_4.clone(), i1_6.clone()],
        0).finish(); let i1_8: u8 = 0u8; let mut i1_9: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_7.clone()],
        1).finish(); i1_9.make_mut().expect("a new constructor").set_u8(0, i1_8);
        let i1_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_3.clone(), i1_9.clone()], 0).finish();
        let i1_11: lean_obj::Obj = K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__9.get().clone();
        let i1_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_10.clone(), i1_11.clone()], 0).finish();
        let i1_13: lean_obj::Obj = lean_obj::Obj::boxed(1); let i1_14: lean_obj::Obj = lean_obj::Obj::new_ctor(5,
        [i1_12.clone(), i1_13.clone()], 0).finish();
        let i1_15: lean_obj::Obj = K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__11.get().clone();
        let i1_16: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_14.clone(), i1_15.clone()], 0).finish();
        let i1_17: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_16.clone(), i1_2.clone()], 0).finish();
        let i1_18: lean_obj::Obj = K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__13.get().clone();
        let i1_19: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_17.clone(), i1_18.clone()], 0).finish();
        let i1_20: lean_obj::Obj = K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__16.get().clone();
        let i1_21: lean_obj::Obj = K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__17.get().clone();
        let i1_22: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_21.clone(), i1_19.clone()], 0).finish();
        let i1_23: lean_obj::Obj = K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__18.get().clone();
        let i1_24: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_22.clone(), i1_23.clone()], 0).finish();
        let i1_25: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_20.clone(), i1_24.clone()], 0).finish();
        let mut i1_26: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_25.clone()], 1).finish(); i1_26.make_mut().expect(
        "a new constructor").set_u8(0, i1_8); i1_26 };
    x_5
}
}
lean_obj::import! {
    fn call_l_lean_name_reprprec(a0: lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_reprPrec";
    pap fn pap_l_lake_instreprmodulefacet_repr_boxed_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lake_instReprModuleFacet_repr___boxed" / 4;
}
lean_types::lean_items! {
/// `Lake.instReprModuleFacet.repr._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("{ "));
    x_1
});
/// `Lake.instReprModuleFacet.repr._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("name"));
    x_1
});
/// `Lake.instReprModuleFacet.repr._redArg._closed_10`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__10: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("data_eq"));
    x_1
});
/// `Lake.instReprModuleFacet.repr._redArg._closed_11`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__11: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__10.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprModuleFacet.repr._redArg._closed_12`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__12: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("_"));
    x_1
});
/// `Lake.instReprModuleFacet.repr._redArg._closed_13`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__13: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__12.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprModuleFacet.repr._redArg._closed_14`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__14: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(" }"));
    x_1
});
/// `Lake.instReprModuleFacet.repr._redArg._closed_15`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__15: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).as_str().chars().count() as u64));
    x_2
});
/// `Lake.instReprModuleFacet.repr._redArg._closed_16`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__16: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__15.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lake.instReprModuleFacet.repr._redArg._closed_17`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__17: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprModuleFacet.repr._redArg._closed_18`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__18: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__14.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprModuleFacet.repr._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprModuleFacet.repr._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lake.instReprModuleFacet.repr._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(" := "));
    x_1
});
/// `Lake.instReprModuleFacet.repr._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__4.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprModuleFacet.repr._redArg._closed_6`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__3.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lake.instReprModuleFacet.repr._redArg._closed_7`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(8);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lake.instReprModuleFacet.repr._redArg._closed_8`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(","));
    x_1
});
/// `Lake.instReprModuleFacet.repr._redArg._closed_9`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__9: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRMODULEFACET_REPR___REDARG___CLOSED__8.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
}

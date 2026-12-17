//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Language.instInhabitedSnapshotTask`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Language.instInhabitedSnapshotTask", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_language_inst_inhabited_snapshot_task<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_2.clone(),);
        let i1_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let i1_3: lean_obj::Obj = K_L_LEAN_LANGUAGE_INSTINHABITEDSNAPSHOTTASK_DEFAULT___REDARG___CLOSED__0.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LTask::<lean_obj::Obj>::pure(i1_1.clone()));
        let i1_5: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i1_2.clone(), i1_3.clone(), i1_2.clone(), i1_4.clone()],
        0).finish(); i1_5 };
    x_3
}
/// `Lean.Language.instInhabitedSnapshotTask.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Language.instInhabitedSnapshotTask.default", erased = [0], types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_language_inst_inhabited_snapshot_task_default<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_2.clone(),);
        let i1_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let i1_3: lean_obj::Obj = K_L_LEAN_LANGUAGE_INSTINHABITEDSNAPSHOTTASK_DEFAULT___REDARG___CLOSED__0.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LTask::<lean_obj::Obj>::pure(i1_1.clone()));
        let i1_5: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i1_2.clone(), i1_3.clone(), i1_2.clone(), i1_4.clone()],
        0).finish(); i1_5 };
    x_3
}
/// `Lean.Language.instInhabitedSnapshotTask.default._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Language.instInhabitedSnapshotTask.default._redArg",
    types(x0 = "lean_obj::Obj")
)]
pub fn lean_language_inst_inhabited_snapshot_task_default_red_arg<A1: lean_obj::Value>(x_1: A1) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = K_L_LEAN_LANGUAGE_INSTINHABITEDSNAPSHOTTASK_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LTask::<lean_obj::Obj>::pure(x_1.clone()));
    let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_3.clone(), x_2.clone(), x_4.clone()],
        0).finish();
    x_5
}
}
lean_obj::import! {
    fn call_l_lean_language_snapshottask_defaultreportingrange(
        a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Language_SnapshotTask_defaultReportingRange";
}
lean_types::lean_items! {
/// `Lean.Language.instInhabitedSnapshotTask.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_LANGUAGE_INSTINHABITEDSNAPSHOTTASK_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = call_l_lean_language_snapshottask_defaultreportingrange(&x_1);
    x_2
});
}

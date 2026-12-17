//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Server.instInhabitedServerTask`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Server.instInhabitedServerTask", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_server_inst_inhabited_server_task<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LTask::<lean_obj::Obj>::pure(x_2.clone()));
    x_3
}
/// `Lean.Server.instInhabitedServerTask.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Server.instInhabitedServerTask.default", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_server_inst_inhabited_server_task_default<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LTask::<lean_obj::Obj>::pure(x_2.clone()));
    x_3
}
}

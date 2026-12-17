//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Elab.Command.instInhabitedStatefulLinter`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Elab.Command.instInhabitedStatefulLinter", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn lean_elab_command_inst_inhabited_stateful_linter() -> lean_obj::Obj {
    let x_3: lean_obj::Obj = lean_obj::Obj::boxed(0);
    x_3
}
/// `Lean.Elab.Command.instInhabitedStatefulLinter.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Elab.Command.instInhabitedStatefulLinter.default", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn lean_elab_command_inst_inhabited_stateful_linter_default() -> lean_obj::Obj {
    let x_3: lean_obj::Obj = lean_obj::Obj::boxed(0);
    x_3
}
}

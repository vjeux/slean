//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Elab.Command.Structure.instDecidableEqStructFieldKind`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Elab.Command.Structure.instDecidableEqStructFieldKind",
    boxed,
    types(x0 = "&lean_types::lean::elab::structure::StructFieldKind", x1 = "&lean_types::lean::elab::structure::StructFieldKind")
)]
pub fn lean_elab_command_structure_inst_decidable_eq_struct_field_kind<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1,
        x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: u8 = call_l_lean_elab_command_structure_instdecidableeqstructfieldkind_deceq(x_1, x_2);
    (x_3) != 0
}
}
lean_obj::import! {
    fn call_l_lean_elab_command_structure_instdecidableeqstructfieldkind_deceq(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj) -> u8 = "l_Lean_Elab_Command_Structure_instDecidableEqStructFieldKind_decEq";
}

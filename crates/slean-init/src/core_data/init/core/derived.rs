//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `instBEqOption.beq`: lean-types' `derive_hand::option_beq_by_inst`.
#[lean_obj::lean_export("instBEqOption.beq", erased = [0], boxed, red_arg(x1, x2, x3), red_arg_boxed)]
pub fn inst_beq_option_beq(inst: lean_types::init::prelude::BEq<lean_obj::Obj>, a: lean_types::Option<lean_obj::Obj>,
        b: lean_types::Option<lean_obj::Obj>) -> bool {
    lean_types::derive_hand::option_beq_by_inst(&inst, &a, &b)
}
}

//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.instBEqSourceInfo_lean.beq`.
#[lean_obj::lean_export("Lean.instBEqSourceInfo_lean.beq", boxed)]
pub fn lean_inst_beq_source_info_lean_beq(a: lean_types::init::prelude::SourceInfo,
        b: lean_types::init::prelude::SourceInfo) -> bool {
    BEq::beq(&a, &b)
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.instBEqSourceInfo_lean.beq`.
    pap fn lean_inst_beq_source_info_lean_closure() -> lean_obj::closure::Closure = "l_Lean_instBEqSourceInfo__lean_beq___boxed" / 2;
}
/// `Lean.instBEqSourceInfo_lean`: the closure over its one method.
#[lean_obj::lean_export("Lean.instBEqSourceInfo_lean", module = "Lean.Syntax")]
pub fn lean_inst_beq_source_info_lean() -> lean_types::init::prelude::BEq<lean_types::init::prelude::SourceInfo> {
    <lean_types::init::prelude::BEq<lean_types::init::prelude::SourceInfo> as lean_types::init::prelude::BEqApi<lean_types::init::prelude::SourceInfo>>::mk(
        lean_obj::Value::into_obj(lean_inst_beq_source_info_lean_closure()))
}
}

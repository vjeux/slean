//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `instReprSourceInfo.repr`.
#[lean_obj::lean_export("instReprSourceInfo.repr", boxed)]
pub fn inst_repr_source_info_repr(x: lean_types::init::prelude::SourceInfo,
        prec: &lean_obj::Nat) -> lean_types::init::data::format::basic::Format {
    Repr::repr_prec::<Rt>(&x, lean_types::derive::prec_of(prec))
}
lean_obj::import! {
    /// The closure compiled code builds over `instReprSourceInfo.repr`.
    pap fn inst_repr_source_info_closure() -> lean_obj::closure::Closure = "l_instReprSourceInfo_repr___boxed" / 2;
}
/// `instReprSourceInfo`: the closure over its one method.
#[lean_obj::lean_export("instReprSourceInfo", module = "Init.Data.Repr")]
pub fn inst_repr_source_info() -> lean_types::init::data::repr::Repr<lean_types::init::prelude::SourceInfo> {
    <lean_types::init::data::repr::Repr<lean_types::init::prelude::SourceInfo> as lean_types::init::data::repr::ReprApi<lean_types::init::prelude::SourceInfo>>::mk(
        lean_obj::Value::into_obj(inst_repr_source_info_closure()))
}
}

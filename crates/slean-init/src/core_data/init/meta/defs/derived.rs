//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Meta.instReprConfig.repr`.
#[lean_obj::lean_export("Lean.Meta.instReprConfig.repr", boxed, red_arg(x0 borrowed), red_arg_boxed)]
pub fn lean_meta_inst_repr_config_repr(x: &lean_types::init::meta_types::DSimpConfig,
        prec: &lean_obj::Nat) -> lean_types::init::data::format::basic::Format {
    Repr::repr_prec::<Rt>(x, lean_types::derive::prec_of(prec))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Meta.instReprConfig.repr`.
    pap fn lean_meta_inst_repr_config_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_instReprConfig_repr___boxed" / 2;
}
/// `Lean.Meta.instReprConfig`: the closure over its one method.
#[lean_obj::lean_export("Lean.Meta.instReprConfig", module = "Init.Meta.Defs")]
pub fn lean_meta_inst_repr_config() -> lean_types::init::data::repr::Repr<lean_types::init::meta_types::DSimpConfig> {
    <lean_types::init::data::repr::Repr<lean_types::init::meta_types::DSimpConfig> as lean_types::init::data::repr::ReprApi<lean_types::init::meta_types::DSimpConfig>>::mk(
        lean_obj::Value::into_obj(lean_meta_inst_repr_config_closure()))
}
/// `Lean.Meta.instReprEtaStructMode.repr`.
#[lean_obj::lean_export("Lean.Meta.instReprEtaStructMode.repr", boxed, repr(x0 = u8))]
pub fn lean_meta_inst_repr_eta_struct_mode_repr(x: lean_types::init::meta_types::EtaStructMode,
        prec: &lean_obj::Nat) -> lean_types::init::data::format::basic::Format {
    Repr::repr_prec::<Rt>(&x, lean_types::derive::prec_of(prec))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Meta.instReprEtaStructMode.repr`.
    pap fn lean_meta_inst_repr_eta_struct_mode_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_instReprEtaStructMode_repr___boxed" / 2;
}
/// `Lean.Meta.instReprEtaStructMode`: the closure over its one method.
#[lean_obj::lean_export("Lean.Meta.instReprEtaStructMode", module = "Init.Meta.Defs")]
pub fn lean_meta_inst_repr_eta_struct_mode() -> lean_types::init::data::repr::Repr<lean_types::Boxed<lean_types::init::meta_types::EtaStructMode>> {
    <lean_types::init::data::repr::Repr<lean_types::Boxed<lean_types::init::meta_types::EtaStructMode>> as lean_types::init::data::repr::ReprApi<lean_types::Boxed<lean_types::init::meta_types::EtaStructMode>>>::mk(
        lean_obj::Value::into_obj(lean_meta_inst_repr_eta_struct_mode_closure()))
}
/// `Lean.Meta.instReprConfig_1.repr`.
#[lean_obj::lean_export("Lean.Meta.instReprConfig_1.repr", boxed, red_arg(x0))]
pub fn lean_meta_inst_repr_config_1_repr(x: lean_types::init::meta_types::SimpConfig,
        prec: &lean_obj::Nat) -> lean_types::init::data::format::basic::Format {
    Repr::repr_prec::<Rt>(&x, lean_types::derive::prec_of(prec))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Meta.instReprConfig_1.repr`.
    pap fn lean_meta_inst_repr_config_1_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_instReprConfig__1_repr___boxed" / 2;
}
/// `Lean.Meta.instReprConfig_1`: the closure over its one method.
#[lean_obj::lean_export("Lean.Meta.instReprConfig_1", module = "Init.Meta.Defs")]
pub fn lean_meta_inst_repr_config_1() -> lean_types::init::data::repr::Repr<lean_types::init::meta_types::SimpConfig> {
    <lean_types::init::data::repr::Repr<lean_types::init::meta_types::SimpConfig> as lean_types::init::data::repr::ReprApi<lean_types::init::meta_types::SimpConfig>>::mk(
        lean_obj::Value::into_obj(lean_meta_inst_repr_config_1_closure()))
}
/// `Lean.Meta.instReprTransparencyMode.repr`.
#[lean_obj::lean_export("Lean.Meta.instReprTransparencyMode.repr", boxed, repr(x0 = u8))]
pub fn lean_meta_inst_repr_transparency_mode_repr(x: lean_types::init::meta_types::TransparencyMode,
        prec: &lean_obj::Nat) -> lean_types::init::data::format::basic::Format {
    Repr::repr_prec::<Rt>(&x, lean_types::derive::prec_of(prec))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Meta.instReprTransparencyMode.repr`.
    pap fn lean_meta_inst_repr_transparency_mode_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_instReprTransparencyMode_repr___boxed" / 2;
}
/// `Lean.Meta.instReprTransparencyMode`: the closure over its one method.
#[lean_obj::lean_export("Lean.Meta.instReprTransparencyMode", module = "Init.Meta.Defs")]
pub fn lean_meta_inst_repr_transparency_mode() -> lean_types::init::data::repr::Repr<lean_types::Boxed<lean_types::init::meta_types::TransparencyMode>> {
    <lean_types::init::data::repr::Repr<lean_types::Boxed<lean_types::init::meta_types::TransparencyMode>> as lean_types::init::data::repr::ReprApi<lean_types::Boxed<lean_types::init::meta_types::TransparencyMode>>>::mk(
        lean_obj::Value::into_obj(lean_meta_inst_repr_transparency_mode_closure()))
}
/// `Lean.Syntax.instRepr.repr`.
#[lean_obj::lean_export("Lean.Syntax.instRepr.repr", boxed)]
pub fn lean_syntax_inst_repr_repr(x: lean_types::init::prelude::Syntax,
        prec: &lean_obj::Nat) -> lean_types::init::data::format::basic::Format {
    Repr::repr_prec::<Rt>(&x, lean_types::derive::prec_of(prec))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Syntax.instRepr.repr`.
    pap fn lean_syntax_inst_repr_closure() -> lean_obj::closure::Closure = "l_Lean_Syntax_instRepr_repr___boxed" / 2;
}
/// `Lean.Syntax.instRepr`: the closure over its one method.
#[lean_obj::lean_export("Lean.Syntax.instRepr", module = "Init.Meta.Defs")]
pub fn lean_syntax_inst_repr() -> lean_types::init::data::repr::Repr<lean_types::init::prelude::Syntax> {
    <lean_types::init::data::repr::Repr<lean_types::init::prelude::Syntax> as lean_types::init::data::repr::ReprApi<lean_types::init::prelude::Syntax>>::mk(
        lean_obj::Value::into_obj(lean_syntax_inst_repr_closure()))
}
/// `Lean.Syntax.instBEqPreresolved.beq`.
#[lean_obj::lean_export("Lean.Syntax.instBEqPreresolved.beq", boxed)]
pub fn lean_syntax_inst_beq_preresolved_beq(a: &lean_types::init::prelude::Preresolved,
        b: &lean_types::init::prelude::Preresolved) -> bool {
    BEq::beq(a, b)
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Syntax.instBEqPreresolved.beq`.
    pap fn lean_syntax_inst_beq_preresolved_closure() -> lean_obj::closure::Closure = "l_Lean_Syntax_instBEqPreresolved_beq___boxed" / 2;
}
/// `Lean.Syntax.instBEqPreresolved`: the closure over its one method.
#[lean_obj::lean_export("Lean.Syntax.instBEqPreresolved", module = "Init.Meta.Defs")]
pub fn lean_syntax_inst_beq_preresolved() -> lean_types::init::prelude::BEq<lean_types::init::prelude::Preresolved> {
    <lean_types::init::prelude::BEq<lean_types::init::prelude::Preresolved> as lean_types::init::prelude::BEqApi<lean_types::init::prelude::Preresolved>>::mk(
        lean_obj::Value::into_obj(lean_syntax_inst_beq_preresolved_closure()))
}
/// `Lean.Syntax.instReprPreresolved.repr`.
#[lean_obj::lean_export("Lean.Syntax.instReprPreresolved.repr", boxed)]
pub fn lean_syntax_inst_repr_preresolved_repr(x: lean_types::init::prelude::Preresolved,
        prec: &lean_obj::Nat) -> lean_types::init::data::format::basic::Format {
    Repr::repr_prec::<Rt>(&x, lean_types::derive::prec_of(prec))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Syntax.instReprPreresolved.repr`.
    pap fn lean_syntax_inst_repr_preresolved_closure() -> lean_obj::closure::Closure = "l_Lean_Syntax_instReprPreresolved_repr___boxed" / 2;
}
/// `Lean.Syntax.instReprPreresolved`: the closure over its one method.
#[lean_obj::lean_export("Lean.Syntax.instReprPreresolved", module = "Init.Meta.Defs")]
pub fn lean_syntax_inst_repr_preresolved() -> lean_types::init::data::repr::Repr<lean_types::init::prelude::Preresolved> {
    <lean_types::init::data::repr::Repr<lean_types::init::prelude::Preresolved> as lean_types::init::data::repr::ReprApi<lean_types::init::prelude::Preresolved>>::mk(
        lean_obj::Value::into_obj(lean_syntax_inst_repr_preresolved_closure()))
}
}
